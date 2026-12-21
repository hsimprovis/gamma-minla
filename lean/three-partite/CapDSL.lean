import CapProgram
namespace Cap.Machine

structure Env (X V : Type) where
  input : X → Input
  vars : X → V → Int

def Expr.rename : {V U : Type} → (V → U) → Expr V → Expr U
  | _,_,_, .num i => .num i
  | _,_,_, .n => .n
  | _,_,_, .e => .e
  | _,_,_, .k => .k
  | _,_,f, .var i => .var (f i)
  | _,_,f, .read r a => .read r (rename f a)
  | _,_,f, .bin o a b => .bin o (rename f a) (rename f b)
  | _,_,f, .branch c a b => .branch (rename f c) (rename f a) (rename f b)
  | _,_,f, .loop count a => .loop (rename f count) (rename (Option.map f) a)

theorem Expr.ren {U V : Type} (I : Input) (a : Expr V) (f : V → U) (s : V → Int)
    (t : U → Int) (h : ∀ v, t (f v) = s v) : (a.rename f).eval I t = a.eval I s := by
  induction a generalizing U with
  | loop n a ih jh =>
    rw [rename,eval,eval,ih f s t h]
    apply scongr; intro i; apply jh; intro v; cases v <;> simp [push,h]
  | bin o a b ih jh => simp [rename,eval,ih f s t h,jh f s t h]
  | branch c a b ih jh kh => simp [rename,eval,ih f s t h,jh f s t h,kh f s t h]
  | read r a ih => simp [rename,eval,ih f s t h]
  | _ => simp [rename,eval,h]

namespace Env
variable {X V : Type} (A : Env X V)
def Good (f : X → Int) := ∃ a : Expr V, ∀ x, a.eval (A.input x) (A.vars x) = f x
def GN (f : X → Nat) := A.Good fun x => (f x : Int)
def GP (f : X → Prop) := A.Good fun x => @ite Int (f x) (Classical.propDecidable _) 1 0
def bind (n : X → Nat) : Env (Sigma fun x => Fin (n x)) (Option V) where
  input x := A.input x.1
  vars x := push (A.vars x.1) x.2.val

variable {A} {f g : X → Int} {a b : X → Nat} {p q : X → Prop}

theorem Good.lift (h : A.Good f) (n : X → Nat) : (A.bind n).Good (fun x => f x.1) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.rename some, fun x => ?_⟩
  exact (Expr.ren (A.input x.1) e some (A.vars x.1) ((A.bind n).vars x) (fun _ => rfl)).trans (he x.1)
theorem GN.lift (h : A.GN a) (n : X → Nat) : (A.bind n).GN (fun x => a x.1) := Good.lift h n
theorem Good.congr (h : A.Good f) (he : ∀ x, f x = g x) : A.Good g := funext he ▸ h
theorem GN.congr (h : A.GN a) (he : ∀ x, a x = b x) : A.GN b := funext he ▸ h
theorem GN.int (h : A.GN a) : A.Good (fun x => (a x : Int)) := h
theorem Good.const (A : Env X V) (i : Int) : A.Good (fun _ => i) := ⟨.num i, fun _ => rfl⟩
theorem GN.const (A : Env X V) (i : Nat) : A.GN (fun _ => i) := Good.const A i
theorem GN.index (A : Env X V) (n : X → Nat) : (A.bind n).GN (fun x => x.2.val) :=
  ⟨.var none, fun _ => rfl⟩
theorem GN.n (A : Env X V) : A.GN (fun x => (A.input x).n) := ⟨.n, fun _ => rfl⟩
theorem GN.e (A : Env X V) : A.GN (fun x => (A.input x).e) := ⟨.e, fun _ => rfl⟩
theorem GN.k (A : Env X V) : A.GN (fun x => (A.input x).k) := ⟨.k, fun _ => rfl⟩
theorem GN.readU (h : A.GN a) : A.GN fun x => (A.input x).u (a x) := by
  obtain ⟨v,hv⟩ := h; exact ⟨.read false v, fun x => by simp [Expr.eval,hv]⟩
theorem GN.readV (h : A.GN a) : A.GN fun x => (A.input x).v (a x) := by
  obtain ⟨v,hv⟩ := h; exact ⟨.read true v, fun x => by simp [Expr.eval,hv]⟩
theorem Good.add (h : A.Good f) (k : A.Good g) : A.Good (fun x => f x + g x) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .add i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem GN.add (h : A.GN a) (k : A.GN b) : A.GN (fun x => a x + b x) := by
  simpa [GN,GP] using h.int.add k.int
theorem Good.sub (h : A.Good f) (k : A.Good g) : A.Good (fun x => f x - g x) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .sub i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem Good.mul (h : A.Good f) (k : A.Good g) : A.Good (fun x => f x * g x) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .mul i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem GN.mul (h : A.GN a) (k : A.GN b) : A.GN (fun x => a x * b x) := by
  simpa [GN,GP] using h.int.mul k.int
theorem Good.max (h : A.Good f) (k : A.Good g) : A.Good (fun x => max (f x) (g x)) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .max i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem GN.max (h : A.GN a) (k : A.GN b) : A.GN (fun x => max (a x) (b x)) := by
  apply Good.congr (h.int.max k.int); intro; dsimp only; omega
theorem Good.min (h : A.Good f) (k : A.Good g) : A.Good (fun x => min (f x) (g x)) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .min i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem GN.min (h : A.GN a) (k : A.GN b) : A.GN (fun x => min (a x) (b x)) := by
  apply Good.congr (h.int.min k.int); intro; dsimp only; omega
theorem GN.sub (h : A.GN a) (k : A.GN b) : A.GN (fun x => a x - b x) := by
  apply Good.congr ((h.int.sub k.int).max (Good.const A 0)); intro; dsimp only; omega
theorem Good.div (h : A.Good f) (k : A.Good g) : A.Good (fun x => ((f x).toNat / (g x).toNat : Nat)) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .div i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem GN.div (h : A.GN a) (k : A.GN b) : A.GN (fun x => ((a x) / (b x) : Nat)) := by
  simpa [GN,GP] using h.int.div k.int
theorem Good.mod (h : A.Good f) (k : A.Good g) : A.Good (fun x => ((f x).toNat % (g x).toNat : Nat)) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .mod i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem GN.mod (h : A.GN a) (k : A.GN b) : A.GN (fun x => ((a x) % (b x) : Nat)) := by
  simpa [GN,GP] using h.int.mod k.int
theorem Good.lt (h : A.Good f) (k : A.Good g) : A.GP (fun x => f x < g x) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .lt i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem GN.lt (h : A.GN a) (k : A.GN b) : A.GP (fun x => a x < b x) := by
  apply Good.congr (h.int.lt k.int); intro; dsimp only; split <;> split <;> omega
theorem Good.eq (h : A.Good f) (k : A.Good g) : A.GP (fun x => f x = g x) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.bin .eq i j, fun x => by simp [Expr.eval,Op.apply,hi,hj]⟩
theorem GN.eq (h : A.GN a) (k : A.GN b) : A.GP (fun x => a x = b x) := by
  apply Good.congr (h.int.eq k.int); intro; dsimp only; split <;> split <;> omega
theorem Good.ite [∀ x, Decidable (p x)] (h : A.GP p) (hf : A.Good f) (hg : A.Good g) :
    A.Good (fun x => if p x then f x else g x) := by
  obtain ⟨c,hc⟩ := h; obtain ⟨i,hi⟩ := hf; obtain ⟨j,hj⟩ := hg
  exact ⟨.branch c i j, fun x => by by_cases hp : p x <;> simp [Expr.eval,hc,hi,hj,hp]⟩
theorem GN.ite [∀ x, Decidable (p x)] (h : A.GP p) (ha : A.GN a) (hb : A.GN b) :
    A.GN (fun x => if p x then a x else b x) := by
  apply Good.congr (Good.ite h ha.int hb.int); intro x; split <;> simp_all
theorem GP.and (h : A.GP p) (k : A.GP q) : A.GP (fun x => p x ∧ q x) := by
  classical
  apply Good.congr (Good.ite h k (Good.const A 0)); intro x; by_cases hp : p x <;> simp [hp]
theorem GP.or (h : A.GP p) (k : A.GP q) : A.GP (fun x => p x ∨ q x) := by
  classical
  apply Good.congr (Good.ite h (Good.const A 1) k); intro x; by_cases hp : p x <;> simp [hp]
theorem Good.sum {F : (x : X) → Fin (a x) → Int} (ha : A.GN a)
    (h : (A.bind a).Good (fun x => F x.1 x.2)) : A.Good (fun x => Cap.sum (a x) (F x)) := by
  obtain ⟨v,hv⟩ := ha; obtain ⟨b,hb⟩ := h
  exact ⟨.loop v b,fun x => by rw [Expr.eval,hv,Int.toNat_natCast]; exact scongr fun i => hb ⟨x,i⟩⟩
end Env
end Cap.Machine
