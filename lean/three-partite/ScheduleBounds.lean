import Scheduling
import FDimUpper
import FDimLower

/-! From the two objective identities to polynomially bounded scheduling
instances. Duality preserves the whole multiset certificate, in both directions. -/
namespace Gamma.Dim
variable {n : Nat} {g : Graph n}

def opposite (e : Ext g) : Ext (dual g) where
  lt i j := e.lt j i
  irrefl := e.irrefl
  trans h k := e.trans k h
  total h := (e.total h).symm
  arc h := e.arc h

theorem hits_opposite (xs : List (Ext g)) (i j : Fin n) :
    hits (xs.map opposite) i j = hits xs j i := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    rw [List.map_cons, hits_cons, hits_cons, ih]
    rfl

theorem fold_opposite {xs : List (Ext g)} {k : Nat} (h : Fold xs k) :
    Fold (xs.map opposite) k := by
  intro i j hij
  rw [hits_opposite]
  exact h j i ⟨Ne.symm hij.1, hij.2.1, hij.2.2⟩

/-- Ordinary dimension exactly three, stated without a minimization operator. -/
def ExactThree (g : Graph n) : Prop :=
  Three g ∧ ∀ xs : List (Ext g), Fold xs 1 → 3 ≤ xs.length

structure Profile (g : Graph n) : Prop where
  height : HeightLE3 g
  witness : Path3 g
  lower : Lower g
  upper : Upper g
  dimension : ExactThree g

theorem exact_three (lo : Lower g) (hi : Three g) : ExactThree g := by
  refine ⟨hi, ?_⟩
  intro xs h
  have := lo xs 1 h
  omega

theorem Profile.reverse (h : Profile g) : Profile (dual g) := by
  have lo : Lower (dual g) := by
    intro xs k hk
    have hh := h.lower (xs.map opposite) k (fold_opposite hk)
    simpa using hh
  refine ⟨?_, ?_, lo, ?_, exact_three lo ?_⟩
  · intro i j k l hij hjk hkl
    exact h.height l k j i hkl hjk hij
  · obtain ⟨i,j,k,hij,hjk⟩ := h.witness
    exact ⟨k,j,i,hjk,hij⟩
  · obtain ⟨xs,k,hk,hf,ht⟩ := h.upper
    exact ⟨_, k, hk, fold_opposite hf, by simpa using ht⟩
  · obtain ⟨xs,ht,hf⟩ := h.dimension.1
    exact ⟨_, by rw [List.length_map, ht], fold_opposite hf⟩

theorem profile (g : Graph n) (k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    Profile (Reduction.reduction g k).graph := by
  obtain ⟨lo, path⟩ := lower g k hn hk
  obtain ⟨hi, three⟩ := upper (Reduction.reduction g k).vertex
  exact ⟨(Reduction.reduction_family g k).2, path, lo, hi, exact_three lo three⟩

end Gamma.Dim

namespace Gamma.Schedule
open Reduction.Layout (cost_matrix matrix)
open Transfer.Counting (total_bound)
variable {n : Nat}

theorem cost_cap {g : Graph n} {s : Order n} (h : Feasible g s) :
    cost g s ≤ n^3 := by
  rw [cost_matrix, show n^3 = n * (n * n) by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc]]
  have len : (List.finRange n).length = n := by simp
  apply Nat.le_trans (total_bound _ _ (n*n) ?_) (by simp only [len, Nat.le_refl])
  intro u _
  apply Nat.le_trans (total_bound _ _ n ?_) (by simp only [len, Nat.le_refl])
  intro v _
  have := pos_reverse h.1 v
  unfold matrix
  split <;> omega

def bound (I : Reduction.Instance) : Nat :=
  min I.threshold (I.size ^ 3) + offset I.size

theorem bound_small (I : Reduction.Instance) : bound I ≤ 2 * I.size^3 := by
  have off (m : Nat) : offset m ≤ m^3 := by
    rw [offset_formula, Nat.mul_add, Nat.mul_one, ← Nat.pow_succ, show Nat.succ 2 = 3 from rfl]
    have hh : m^2 ≤ m^3 := by
      cases m with
      | zero => decide
      | succ a => rw [Nat.pow_succ (a+1) 2, Nat.mul_succ]; omega
    omega
  unfold bound
  have := off I.size
  omega

theorem cap_iff (I : Reduction.Instance) :
    Reduction.decisionYes I ↔
    ∃ s, Feasible I.graph s ∧ cost I.graph s ≤ min I.threshold (I.size ^ 3) := by
  constructor
  · rintro ⟨s,hs,hc⟩
    exact ⟨s,hs,Nat.le_min.mpr ⟨hc,cost_cap hs⟩⟩
  · rintro ⟨s,hs,hc⟩
    exact ⟨s,hs,Nat.le_trans hc (Nat.min_le_left _ _)⟩

theorem weighted_capped (g : Graph n) (k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    let I := Reduction.reduction g k
    Reduction.independentYes g k ↔ yes I.graph ones (load I.graph) (bound I) :=
  (Reduction.correct n k g hn hk).trans ((cap_iff _).trans (weighted_iff _ _))

theorem unweighted_capped (g : Graph n) (k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    let I := Reduction.reduction g k
    Reduction.independentYes g k ↔ yes (Dim.dual I.graph) (load I.graph) ones (bound I) :=
  (Reduction.correct n k g hn hk).trans ((cap_iff _).trans (unweighted_iff _ _))

end Gamma.Schedule
