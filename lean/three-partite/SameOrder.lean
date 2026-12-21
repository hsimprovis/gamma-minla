import RealSchedules

/-! Both objectives on a common precedence order and a common permutation. -/
namespace Gamma.Schedule
open Transfer Transfer.Counting
open Reduction.Layout (cost_matrix matrix)
variable {n : Nat} {g : Graph n} {s : Order n}

private theorem dual_cost (hs : s.Perm (List.finRange n)) :
    cost (Dim.dual g) s.reverse = cost g s := by
  rw [cost_matrix, cost_matrix, total_swap (matrix (Dim.dual g) s.reverse)]
  apply total_congr
  intro u _
  apply total_congr
  intro v _
  have := pos_reverse hs u
  have := pos_reverse hs v
  unfold matrix Dim.dual
  split <;> omega

theorem same_order_identity (hs : Feasible g s) :
    objective (load (Dim.dual g)) ones s = cost g s + offset n := by
  simpa only [List.reverse_reverse, dual_cost hs.1] using
    unweighted_identity (feasible_reverse hs)

theorem same_order_real (g : Graph n) (b : Nat) :
    yesReal g ones (load g) b ↔ yesReal g (load (Dim.dual g)) ones b := by
  rw [← yes_iff_real, ← yes_iff_real]
  constructor <;> rintro ⟨s, hs, hb⟩ <;> refine ⟨s, hs, ?_⟩
  · rwa [same_order_identity hs, ← weighted_identity hs]
  · rwa [weighted_identity hs, ← same_order_identity hs]

end Gamma.Schedule

namespace Gamma.Reduction.Small
open Schedule

theorem same_order {n : Nat} (g : Graph n) (k : Nat) (hn : 5 ≤ n) (hk : k ≤ n)
    (hs : (pairs g).length ≤ n) (hspan : ∀ i j, (i,j) ∈ pairs g → unit n ≤ j-i) :
    let I := reduction g k
    let p := load (Dim.dual I.graph)
    (∀ i, 1 ≤ p i ∧ p i ≤ 2 * I.size - 1) ∧
    (independentYes g k ↔ yesReal I.graph p ones (bound I)) := by
  obtain ⟨_, _, _, _, _, w, _⟩ := both_real g k hn hk hs hspan
  exact ⟨load_bounds (g := Dim.dual (reduction g k).graph)
    (gamma (reduction g k).vertex).1, w.trans (same_order_real _ _)⟩

#print axioms same_order
end Gamma.Reduction.Small
