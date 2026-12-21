import SmallProfile
import SmallComplete

/-! Two single-machine scheduling reductions with at most cSize * (1+n)^5 jobs. -/
namespace Gamma.Reduction.Small
open Schedule
variable {n : Nat}

/-- The load vector serves as weights on the original order and processing
times on its dual. Both instances have the same capped threshold. -/
theorem both (g : Graph n) (k : Nat) (hn : 5 ≤ n) (hk : k ≤ n)
    (hs : (pairs g).length ≤ n) (hspan : ∀ i j, (i,j) ∈ pairs g → unit n ≤ j-i) :
    let I := reduction g k
    let h := I.graph
    let v := load h
    let b := bound I
    I.size ≤ cSize * (1+n)^5 ∧
    Restricted h ∧ Restricted (Dim.dual h) ∧
    (∀ i, 1 ≤ v i ∧ v i ≤ 2 * I.size - 1) ∧
    b ≤ 2 * I.size^3 ∧
    (independentYes g k ↔ yes h ones v b) ∧
    (independentYes g k ↔ yes (Dim.dual h) v ones b) := by
  obtain ⟨a, d⟩ := restricted g k (by omega) (ordinary_points g)
  have hc := (correct g k hn hk hs hspan).trans (cap_iff _)
  exact ⟨polynomial_bound g k, a, d, load_bounds (gamma (reduction g k).vertex).1,
    bound_small _, hc.trans (weighted_iff _ _), hc.trans (unweighted_iff _ _)⟩

#print axioms both

/-- The same two equivalences for schedules with explicit start times and idle time. -/
theorem both_timed (g : Graph n) (k : Nat) (hn : 5 ≤ n) (hk : k ≤ n)
    (hs : (pairs g).length ≤ n) (hspan : ∀ i j, (i,j) ∈ pairs g → unit n ≤ j-i) :
    let I := reduction g k
    let h := I.graph
    let v := load h
    let b := bound I
    I.size ≤ cSize * (1+n)^5 ∧
    Restricted h ∧ Restricted (Dim.dual h) ∧
    (∀ i, 1 ≤ v i ∧ v i ≤ 2 * I.size - 1) ∧
    b ≤ 2 * I.size^3 ∧
    (independentYes g k ↔ yesIdle h ones v b) ∧
    (independentYes g k ↔ yesIdle (Dim.dual h) v ones b) := by
  obtain ⟨sz, a, d, nums, cap, w, u⟩ := both g k hn hk hs hspan
  exact ⟨sz, a, d, nums, cap, w.trans (yes_iff_idle _ _ _ _),
    u.trans (yes_iff_idle _ _ _ _)⟩

#print axioms both_timed
end Gamma.Reduction.Small
