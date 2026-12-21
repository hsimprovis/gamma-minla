import CapProgram
import BitPolynomial

/-! A fixed arithmetic program has polynomial step count and polynomially
bounded integers. The latter covers all subexpressions and every partial
sum of a loop. The bound is uniform over inputs and environments.
-/
namespace Cap.Machine
open Gamma.Reduction.Binary

def Input.Fits (I : Input) (n : Nat) :=
  I.n ≤ n ∧ I.e ≤ n ∧ I.k ≤ n ∧ (∀ f, I.u f ≤ n) ∧ (∀ f, I.v f ≤ n)

theorem Input.Fits.mono {I : Input} {n m : Nat} (h : I.Fits n) (le : n ≤ m) : I.Fits m :=
  ⟨Nat.le_trans h.1 le, Nat.le_trans h.2.1 le, Nat.le_trans h.2.2.1 le,
   fun f => Nat.le_trans (h.2.2.2.1 f) le, fun f => Nat.le_trans (h.2.2.2.2 f) le⟩

theorem poly_comp {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun t => f (g t)) := by
  obtain ⟨a,b,h⟩ := hf
  exact Poly.mono ((Poly.const a).mul ((hg.add (Poly.const 1)).pow b)) (fun t => h (g t))

private theorem op_bound {a b : Int} {x y : Nat}
    (o : Op) (ha : a.natAbs ≤ x) (hb : b.natAbs ≤ y) :
    (o.apply a b).natAbs ≤ x+y+x*y+1 := by
  have add := Int.natAbs_add_le a b
  have sub := Int.natAbs_sub_le a b
  have mul := Nat.mul_le_mul ha hb
  have div := Nat.div_le_self a.toNat b.toNat
  have mod := Nat.mod_le a.toNat b.toNat
  cases o <;> simp only [Op.apply, Int.natAbs_natCast, Int.natAbs_mul] <;>
    first | omega | split <;> omega

private theorem abs_list {α : Type} (l : List α) (f : α → Int) {M : Nat}
    (h : ∀ i, (f i).natAbs ≤ M) : (l.map f).sum.natAbs ≤ l.length*M := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (h i) ih)

private theorem cost_list {α : Type} (l : List α) (f : α → Nat) {M : Nat}
    (h : ∀ i, f i ≤ M) : (l.map f).sum ≤ l.length*M := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (h i)

namespace Expr
variable {V : Type}

def Root (I : Input) (M : Nat) (x : Expr V) (s : V → Int) :=
  steps I x s ≤ M ∧ (eval I x s).natAbs ≤ M

/-- Bounds on a whole computation. Both alternatives of a branch are
covered, even though the step count charges only the chosen alternative. -/
def Safe (I : Input) (M : Nat) : {V : Type} → Expr V → (V → Int) → Prop
  | _, .num j,s => Root I M (.num j) s
  | _, .n,s => Root I M .n s
  | _, .e,s => Root I M .e s
  | _, .k,s => Root I M .k s
  | _, .var v,s => Root I M (.var v) s
  | _, .read r f,s => Root I M (.read r f) s ∧ Safe I M f s
  | _, .bin o a b,s => Root I M (.bin o a b) s ∧ Safe I M a s ∧ Safe I M b s
  | _, .branch c a b,s =>
    Root I M (.branch c a b) s ∧ Safe I M c s ∧ Safe I M a s ∧ Safe I M b s
  | _, .loop f b,s =>
    Root I M (.loop f b) s ∧ Safe I M f s ∧
      (∀ i, i < (eval I f s).toNat → Safe I M b (push s i)) ∧
      (∀ j, j ≤ (eval I f s).toNat →
        (sum j (fun i => eval I b (push s i.val))).natAbs ≤ M)

theorem Safe.root {I : Input} {M : Nat} {x : Expr V} {s : V → Int}
    (h : Safe I M x s) : Root I M x s := by
  cases x <;> simp only [Safe] at h <;> first | exact h | exact h.1

theorem safe_bound (x : Expr V) :
    ∃ p, Poly p ∧ ∀ n (I : Input) (s : V → Int), I.Fits n → (∀ v, (s v).natAbs ≤ n) →
      ∀ M, p n ≤ M → Safe I M x s := by
  induction x with
  | num j =>
    refine ⟨_, Poly.const (j.natAbs+1), ?_⟩
    intro n I s h hs M hM
    simp only [Safe,Root,steps,eval]; omega
  | n | e | k | var =>
    refine ⟨_, Poly.id.add (Poly.const 1), ?_⟩
    intro n I s h hs M hM
    simp only [Safe,Root,steps,eval,Int.natAbs_natCast]
    unfold Input.Fits at h
    first | omega | exact ⟨by omega, Nat.le_trans (hs _) (by omega)⟩
  | read r f ih =>
    obtain ⟨p,hp,h⟩ := ih
    refine ⟨_, (hp.add Poly.id).add (Poly.const 1), ?_⟩
    intro n I s hi hs M hM
    have a := (h n I s hi hs _ (Nat.le_refl _)).root
    refine ⟨?_,h n I s hi hs M (by omega)⟩
    unfold Root at a
    simp only [Root,steps,eval,Int.natAbs_natCast]
    have u := hi.2.2.2.1 (eval I f s).toNat
    have v := hi.2.2.2.2 (eval I f s).toNat
    split <;> omega
  | bin o a b ia ib =>
    obtain ⟨p,hp,ha⟩ := ia
    obtain ⟨q,hq,hb⟩ := ib
    refine ⟨_, ((hp.add hq).add (hp.mul hq)).add (Poly.const 1), ?_⟩
    intro n I s hi hs M hM
    have x := (ha n I s hi hs _ (Nat.le_refl _)).root
    have y := (hb n I s hi hs _ (Nat.le_refl _)).root
    refine ⟨?_,ha n I s hi hs M (by omega),hb n I s hi hs M (by omega)⟩
    simp only [Root,steps,eval]
    exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add x.1 y.1) 1) (by omega),
      Nat.le_trans (op_bound o x.2 y.2) hM⟩
  | branch c a b ic ia ib =>
    obtain ⟨p,hp,hc⟩ := ic
    obtain ⟨q,hq,ha⟩ := ia
    obtain ⟨r,hr,hb⟩ := ib
    refine ⟨_, ((hp.add hq).add hr).add (Poly.const 1), ?_⟩
    intro n I s hi hs M hM
    have x := (hc n I s hi hs _ (Nat.le_refl _)).root
    have y := (ha n I s hi hs _ (Nat.le_refl _)).root
    have z := (hb n I s hi hs _ (Nat.le_refl _)).root
    refine ⟨?_,hc n I s hi hs M (by omega),ha n I s hi hs M (by omega),hb n I s hi hs M (by omega)⟩
    unfold Root at x y z
    simp only [Root,steps,eval]
    split <;> omega
  | loop f b iF iB =>
    obtain ⟨p,hp,hf⟩ := iF
    obtain ⟨q,hq,hb⟩ := iB
    let r := fun n => q (n+p n)
    have hr : Poly r := poly_comp hq (Poly.id.add hp)
    refine ⟨_, ((hp.add hr).add (Poly.const 1)).add (hp.mul (hr.add (Poly.const 1))), ?_⟩
    intro n I s hi hs M hM
    have x := (hf n I s hi hs _ (Nat.le_refl _)).root
    let k := (eval I f s).toNat
    have hk : k ≤ p n := by have := x.2; unfold k; omega
    have body (i : Nat) (h : i < k) (m : Nat) (hm : r n ≤ m) :
        Safe I m b (push s i) := by
      apply hb (n+p n) I _ (hi.mono (by omega)) _ m hm
      rintro (_ | v)
      · simp only [push,Int.natAbs_natCast]; omega
      · exact Nat.le_trans (hs v) (by omega)
    have partialBound (j : Nat) (hj : j ≤ k) :
        (sum j (fun i => eval I b (push s i.val))).natAbs ≤ M := by
      have h := abs_list (List.finRange j) (fun i => eval I b (push s i.val))
        (fun i => (body i.val (Nat.lt_of_lt_of_le i.isLt hj) _ (Nat.le_refl _)).root.2)
      rw [List.length_finRange] at h
      have := Nat.mul_le_mul (Nat.le_trans hj hk) (show r n ≤ r n+1 by omega)
      unfold sum tot; omega
    refine ⟨?_, hf n I s hi hs M (by omega), fun i h => body i h M (by omega), partialBound⟩
    simp only [Root,steps,eval]
    refine ⟨?_, partialBound k (Nat.le_refl _)⟩
    have h := cost_list (List.finRange k) (fun i => steps I b (push s i.val) + 1)
      (fun i => Nat.add_le_add_right (body i.val i.isLt _ (Nat.le_refl _)).root.1 1)
    rw [List.length_finRange] at h
    have := Nat.mul_le_mul_right (r n + 1) hk
    have := x.1
    unfold k at *
    omega

theorem bounded (x : Expr V) :
    ∃ p, Poly p ∧ ∀ n (I : Input) (s : V → Int), I.Fits n → (∀ v, (s v).natAbs ≤ n) →
      steps I x s ≤ p n ∧ (eval I x s).natAbs ≤ p n := by
  obtain ⟨p,hp,h⟩ := safe_bound x
  exact ⟨p,hp,fun n I s hi hs => (h n I s hi hs _ (Nat.le_refl _)).root⟩

end Expr
end Cap.Machine
