import ScheduleBounds
import IdleTime
import Intervals
import Size

/-!
# Independent Set to two scheduling problems on the same restricted family

The theorem is stated for the actual graphs emitted by the MinLA reduction.
The shared numerical vector is used as weights on the original order and
processing times on the opposite order. Both use the same capped threshold.
-/
namespace Gamma.Schedule
open Reduction (reduction independentYes)
variable {n : Nat}

structure Restricted (g : Graph n) : Prop where
  intervals : Dim.Interval g
  structureBounds : Dim.Profile g
  completeEnds : Dim.CompleteEnds g

/-- Both schedules have bounded positive data. The order has height and
ordinary dimension exactly three. For fractional dimension use the lower
bound on every multiset ratio and the upper bound witnessed by a multiset. -/
theorem both (g : Graph n) (k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    let I := reduction g k
    let h := I.graph
    let v := load h
    let b := bound I
    I.size ≤ Reduction.Size.cSize * (n + 1)^57 ∧
    Restricted h ∧ Restricted (Dim.dual h) ∧
    (∀ i, 1 ≤ v i ∧ v i ≤ 2 * I.size - 1) ∧
    b ≤ 2 * I.size^3 ∧
    (independentYes g k ↔ yes h ones v b) ∧
    (independentYes g k ↔ yes (Dim.dual h) v ones b) := by
  have hp := Dim.profile g k hn hk
  have he := Dim.completeEnds g k
  have hi := Dim.interval (reduction g k)
  exact ⟨Reduction.Size.polynomial_bound g k, ⟨hi.1, hp, he.1⟩, ⟨hi.2, hp.reverse, he.2⟩,
    load_bounds (Reduction.reduction_family g k).1.1, bound_small _,
    weighted_capped g k hn hk, unweighted_capped g k hn hk⟩

#print axioms both

/-- The same conclusions when start times are explicit and gaps are allowed. -/
theorem both_timed (g : Graph n) (k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    let I := reduction g k
    let h := I.graph
    let v := load h
    let b := bound I
    I.size ≤ Reduction.Size.cSize * (n + 1)^57 ∧
    Restricted h ∧ Restricted (Dim.dual h) ∧
    (∀ i, 1 ≤ v i ∧ v i ≤ 2 * I.size - 1) ∧
    b ≤ 2 * I.size^3 ∧
    (independentYes g k ↔ yesIdle h ones v b) ∧
    (independentYes g k ↔ yesIdle (Dim.dual h) v ones b) := by
  obtain ⟨sz, a, d, nums, cap, w, u⟩ := both g k hn hk
  exact ⟨sz, a, d, nums, cap, w.trans (yes_iff_idle _ _ _ _),
    u.trans (yes_iff_idle _ _ _ _)⟩

#print axioms both_timed
end Gamma.Schedule
