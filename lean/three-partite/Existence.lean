import Gamma

/-!
# Feasibility and existence of a minimum

Sorting by reverse inclusion of successor sets provides a feasible
arrangement. The exhaustive solver can therefore never fail on a Γ graph.
-/

namespace Gamma

variable {n : Nat}

def largerFirst (g : Graph n) (u v : Fin n) : Bool := decide (SubsetOut g v u)

def initialOrder (g : Graph n) : Order n :=
  (List.finRange n).mergeSort (largerFirst g)

theorem initial_sorted {g : Graph n} (hg : IsGamma g) :
    (initialOrder g).Pairwise (fun u v => largerFirst g u v = true) := by
  apply List.sorted_mergeSort
  · intro a b c hab hbc
    simp only [largerFirst, decide_eq_true_eq] at hab hbc ⊢
    exact fun x hx => hab x (hbc x hx)
  · intro a b
    simp only [largerFirst, Bool.or_eq_true, decide_eq_true_eq]
    exact hg.2 b a

theorem sorted_forward {g : Graph n} (hg : IsGamma g) {u v : Fin n}
    (huv : Arc g u v) (p : Order n)
    (hs : p.Pairwise (fun x y => largerFirst g x y = true)) (hu : u ∈ p) :
    pos p u < pos p v := by
  have hne : u ≠ v := fun he => hg.1 v (he ▸ huv)
  induction p with
  | nil => simp at hu
  | cons x q ih =>
    obtain ⟨hx, hq⟩ := List.pairwise_cons.mp hs
    by_cases he : x = u
    · subst x
      simp [pos, List.idxOf_cons, cond_eq_if, hne]
    · have huq : u ∈ q := (List.mem_cons.mp hu).resolve_left (Ne.symm he)
      have hv : x ≠ v := by
        intro hv
        subst x
        have hsub : SubsetOut g u v := of_decide_eq_true (hx u huq)
        exact hg.1 v (hsub v huv)
      simpa [pos, List.idxOf_cons, cond_eq_if, he, hv] using ih hq huq

theorem initial_feasible {g : Graph n} (hg : IsGamma g) : Feasible g (initialOrder g) := by
  have hp : (initialOrder g).Perm (List.finRange n) := List.mergeSort_perm _ _
  refine ⟨hp, fun u v huv => ?_⟩
  exact sorted_forward hg huv _ (initial_sorted hg) (hp.mem_iff.mpr (mem_vertices u))

theorem exhaustive_optimal {g : Graph n} (hg : IsGamma g) :
    ∃ p, exhaustive g = some p ∧ Optimal g p := by
  have h := exhaustive_correct g
  cases he : exhaustive g with
  | none =>
    rw [he] at h
    exact False.elim (h _ (initial_feasible hg))
  | some p =>
    rw [he] at h
    exact ⟨p, rfl, h⟩

end Gamma
