import PairBounds

/-! A uniform bounded-loop verifier language with two immutable certificate
arrays and a binary adjacency matrix. Every instruction has a fixed meaning.
The semantics evaluate operands and all loop iterations (no short circuit).
Work counts word reads, primitive operations, and loop overhead. -/
namespace Gamma.MemberRAM
open Gamma.Transfer

abbrev Matrix (n : Nat) := Vector (Vector Bool n) n
structure Cert (n : Nat) where
  atPos : Vector (Fin n) n
  rank : Vector (Fin n) n

inductive V : Nat → Type
  | var : Fin k → V k
  | atPos : V k → V k
  | rank : V k → V k

def V.value (c : Cert n) (env : Fin k → Fin n) : V k → Fin n
  | .var i => env i
  | .atPos i => c.atPos.get (i.value c env)
  | .rank i => c.rank.get (i.value c env)

def V.steps : V k → Nat
  | .var _ => 1
  | .atPos i | .rank i => i.steps + 1

inductive Op where | eq | le | lt | and | or | imp | sub
def Op.val : Op → Nat → Nat → Nat
  | .eq, a,b => if a=b then 1 else 0
  | .le, a,b => if a≤b then 1 else 0
  | .lt, a,b => if a<b then 1 else 0
  | .and,a,b => if a=1 ∧ b=1 then 1 else 0
  | .or, a,b => if a=1 ∨ b=1 then 1 else 0
  | .imp,a,b => if a=1 → b=1 then 1 else 0
  | .sub,a,b => a-b

inductive E : Nat → Type
  | pos : V k → E k
  | adj : V k → V k → E k
  | one : E k
  | bound : E k
  | bin : Op → E k → E k → E k
  | gate : E k → E k → E k
  | sum : E (k+1) → E k
  | all : E (k+1) → E k

def loopResult (all : Bool) (xs : List (Nat × Nat)) : Nat × Nat :=
  (if all then if xs.all (fun a => a.1 == 1) then 1 else 0 else (xs.map Prod.fst).sum,
   2 + total (fun a => a.2+4) xs)

def E.run (g : Matrix n) (b : Nat) (c : Cert n) :
    {k : Nat} → E k → (Fin k → Fin n) → Nat × Nat
  | _, .pos i, env => ((i.value c env).val, i.steps)
  | _, .adj i j, env =>
    (if (g.get (i.value c env)).get (j.value c env) then 1 else 0, i.steps+j.steps+2)
  | _, .one, _ => (1,1)
  | _, .bound, _ => (b,1)
  | _, .bin op x y, env =>
    let a := x.run g b c env
    let d := y.run g b c env
    (op.val a.1 d.1, a.2+d.2+1)
  | _, .gate x y, env =>
    let a := x.run g b c env
    let d := y.run g b c env
    (if a.1=1 then d.1 else 0, a.2+d.2+1)
  | _, .sum x, env => loopResult false ((List.finRange n).map (fun i => x.run g b c (Fin.cases i env)))
  | _, .all x, env => loopResult true ((List.finRange n).map (fun i => x.run g b c (Fin.cases i env)))

def E.work (n : Nat) : E k → Nat
  | .pos i => i.steps
  | .adj i j => i.steps+j.steps+2
  | .one | .bound => 1
  | .bin _ x y | .gate x y => x.work n + y.work n + 1
  | .sum x | .all x => 2+n*(x.work n+4)

private theorem loop_steps {l : List α} {f : α → Nat × Nat}
    (h : ∀ i ∈ l, (f i).2 = t) (b : Bool) :
    (loopResult b (l.map f)).2 = 2+l.length*(t+4) := by
  unfold loopResult
  simp only
  congr 1
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,total,Nat.add_mul,Nat.one_mul]
    rw [h a (by simp), ih (fun i hi => h i (by simp [hi]))]
    omega

theorem steps_eq (e : E k) (g : Matrix n) (b : Nat) (c : Cert n) (env : Fin k → Fin n) :
    (e.run g b c env).2 = e.work n := by
  induction e with
  | pos | adj | one | bound => rfl
  | bin _ a d ha hd | gate a d ha hd => simp [E.run,E.work,ha,hd]
  | sum x ih | all x ih =>
    simp only [E.run,E.work]
    simpa only [List.length_finRange] using
      loop_steps (l:=List.finRange n) (f:=fun i => x.run g b c (Fin.cases i env)) (fun i _ => ih _) _

def z : V (k+1) := .var 0
def o : V (k+2) := .var (0 : Fin (k+1)).succ
def t : V (k+3) := .var (0 : Fin (k+1)).succ.succ
def th : V (k+4) := .var (0 : Fin (k+1)).succ.succ.succ

def inverse : E 0 := .all (.bin .and (.bin .eq (.pos (.rank (.atPos z))) (.pos z))
  (.bin .eq (.pos (.atPos (.rank z))) (.pos z)))
def forward : E 0 := .all (.all (.bin .imp (.adj o z)
  (.bin .lt (.pos (.rank o)) (.pos (.rank z)))))
def length : E 0 := .sum (.sum (.gate (.adj o z)
  (.bin .sub (.pos (.rank z)) (.pos (.rank o)))))
def nesting : E 0 := .all (.all (.bin .or
  (.all (.bin .imp (.adj t z) (.adj o z)))
  (.all (.bin .imp (.adj o z) (.adj t z)))))
def loopless : E 0 := .all (.bin .imp (.adj z z) (.bin .lt .one .one))
def height : E 0 := .all (.all (.all (.all (.bin .imp
  (.bin .and (.adj th t) (.adj t o)) (.bin .imp (.adj o z) (.bin .lt .one .one))))))
def limit : E 0 := .bin .and inverse (.bin .and forward (.bin .le length .bound))
def verifier : E 0 := .bin .and limit (.bin .and loopless (.bin .and nesting height))

theorem polynomial_steps (g : Matrix n) (b : Nat) (c : Cert n) :
    (verifier.run g b c Fin.elim0).2 ≤ 300*(n+1)^4 := by
  rw [steps_eq]
  simp only [verifier, limit, inverse, forward, length, loopless, nesting, height,
    z, o, t, th, E.work, V.steps, Nat.pow_succ, Nat.pow_zero]
  grind

end Gamma.MemberRAM
