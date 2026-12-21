import CapProgramTable
import CapTriangle
import CapFrontRaw

/-! Compile the disjoint triangle into the program by rewriting input
accesses. Reads beyond the three added edges still return zero. -/
namespace Cap.Machine
open Layout
variable {n e R : Nat}

namespace Input

def ofTwoPage (P : TwoPage n e) (k : Nat) : Input where
  n := n
  e := e
  k := k
  u i := if h : i < e then (P.u ⟨i,h⟩).val else 0
  v i := if h : i < e then (P.v ⟨i,h⟩).val else 0

theorem fits_twoPage (P : TwoPage n e) (k : Nat) (hk : k ≤ n) :
    (ofTwoPage P k).Fits (n+e) := by
  refine ⟨by simp [ofTwoPage], by simp [ofTwoPage], by simp only [ofTwoPage]; omega, ?_, ?_⟩
  · intro f; simp only [ofTwoPage]; split <;> omega
  · intro f; simp only [ofTwoPage]; split <;> omega

def padded (I : Input) : Input where
  n := I.n + 3
  e := I.e + 3
  k := I.k + 1
  u i := if i < I.e then I.u i else if i < I.e + 3 then
          (if i = I.e+1 then I.n+1 else I.n) else 0
  v i := if i < I.e then I.v i else if i < I.e + 3 then
          (if i = I.e then I.n+1 else I.n+2) else 0

theorem padded_eq (P : TwoPage n e) (hR : 3 ≤ R) (k : Nat) :
    (ofTwoPage P k).padded = ofSource (P.attach hR) (k+1) := by
  simp only [padded,ofTwoPage,ofSource]
  congr 1
  · funext i
    simp only [TwoPage.attach_u]
    split <;> split <;> simp_all <;> omega
  · funext i
    simp only [TwoPage.attach_v]
    split <;> split <;> simp_all <;> omega

end Input

namespace Expr
variable {V : Type}

/-- The quotient by one coerces a signed index to the natural index
used by the read operation, including on negative values. -/
private def padRead (right : Bool) (f : Expr V) : Expr V :=
  let i := bin .div f (.num 1)
  branch (bin .lt i .e) (read right i)
    (branch (bin .lt i (bin .add .e (.num 3)))
      (if right then
        branch (bin .eq i .e) (bin .add .n (.num 1)) (bin .add .n (.num 2))
      else
        branch (bin .eq i (bin .add .e (.num 1))) (bin .add .n (.num 1)) .n)
      (.num 0))

private theorem eval_padRead (I : Input) (r : Bool) (f : Expr V) (s : V → Int) :
    eval I (padRead r f) s = (if r then I.padded.v else I.padded.u) (eval I f s).toNat := by
  have reindex (z : Int) : (max z 0).toNat = z.toNat := by omega
  cases r <;> simp [padRead,eval,Op.apply,Input.padded,reindex] <;>
    repeat' first | omega | split

def pad : {V : Type} → Expr V → Expr V
  | _, .num j => .num j
  | _, .n => .bin .add .n (.num 3)
  | _, .e => .bin .add .e (.num 3)
  | _, .k => .bin .add .k (.num 1)
  | _, .var v => .var v
  | _, .read r f => padRead r (pad f)
  | _, .bin o a b => .bin o (pad a) (pad b)
  | _, .branch c a b => .branch (pad c) (pad a) (pad b)
  | _, .loop f b => .loop (pad f) (pad b)

theorem eval_pad (I : Input) (x : Expr V) (s : V → Int) :
    eval I x.pad s = eval I.padded x s := by
  induction x with
  | n | e | k | num | var => simp [eval,pad,Op.apply,Input.padded]
  | read r f ih => rw [pad,eval_padRead,ih,eval]
  | bin o a b ia ib => rw [pad,eval,ia,ib,eval]
  | branch c a b ic ia ib => rw [pad,eval,ic,ia,ib,eval]
  | loop f b ia ib =>
    simp only [pad,eval,ib]
    exact congrArg (fun k => sum k (fun i => eval I.padded b (push s i.val)))
      (congrArg Int.toNat (ia s))

end Expr

def Table.pad (t : Table) : Table :=
  ⟨t.mobiles.pad,t.guards.pad,t.weighted.pad,t.unweighted.pad,t.lo.pad,t.hi.pad,
    t.w.pad,t.p.pad,t.guardW.pad,t.guardP.pad⟩

end Cap.Machine
