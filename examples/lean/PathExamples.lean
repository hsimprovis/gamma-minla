import Complete

/-! The two path inputs in Gamma-path-cycle-instances.json, with k = 2. -/
namespace Gamma.Reduction.PathExamples

def path (n : Nat) : Graph n := fun i j => decide (i.val+1 = j.val ∨ j.val+1 = i.val)

theorem p3_edges : pairs (path 3) = [(0,1), (1,2)] := by decide +kernel
theorem p4_edges : pairs (path 4) = [(0,1), (1,2), (2,3)] := by decide +kernel

theorem p3_independent : independentYes (path 3) 2 :=
  ⟨[0,2], by decide, by decide, by decide +kernel⟩

theorem p4_independent : independentYes (path 4) 2 :=
  ⟨[0,2], by decide, by decide, by decide +kernel⟩

theorem p3_decision : decisionYes (reduction (path 3) 2) :=
  (correct 3 2 _ (by decide) (by decide)).mp p3_independent

theorem p4_decision : decisionYes (reduction (path 4) 2) :=
  (correct 4 2 _ (by decide) (by decide)).mp p4_independent

theorem p3_counts : (reduction (path 3) 2).A = 1280002 ∧
    (reduction (path 3) 2).middles.length = 18 := by decide +kernel

theorem p4_counts : (reduction (path 4) 2).A = 3750002 ∧
    (reduction (path 4) 2).middles.length = 24 := by decide +kernel

/-- The alternating orientation of P4, drawn in the repository overview. -/
def alternating : Graph 4 := fun i j =>
  path 4 i j && decide (i.val % 2 = 0)

theorem alternating_arcs : arcs alternating = [(0,1),(2,1),(2,3)] := by decide +kernel
theorem alternating_gamma : IsGamma alternating := by decide +kernel

end Gamma.Reduction.PathExamples
