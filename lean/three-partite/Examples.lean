import Complexity
import Existence
import Paths

/-! Small checks of the graph model, reference solver, and machine. -/
namespace Gamma.Examples

set_option synthInstance.maxSize 512

def chain (n : Nat) : Graph n := fun i j => decide (i < j)

example : exhaustive (chain 0) = some [] := by decide +kernel
example : IsGamma (chain 3) ∧ HeightLE3 (chain 3) := by decide +kernel
example : IsGamma (chain 4) ∧ ¬ HeightLE3 (chain 4) := by decide +kernel
example : exhaustive (chain 3) = some [0,1,2] := by decide +kernel
example : cost (chain 3) [0,1,2] = 4 := by decide +kernel
example : ¬ Feasible (chain 3) [0,2,1] := by decide +kernel
example : ¬ Feasible (chain 3) [0,0,2] := by decide +kernel
example : exhaustive (fun (_ _ : Fin 1) => true) = none := by decide +kernel

def two : Graph 5 := fun u v =>
  (u == 0 && decide (2 ≤ v.val)) || (u == 1 && decide (3 ≤ v.val)) ||
  ((u == 2 || u == 3) && v == 4)

example : TwoSource two 0 1 := by decide +kernel
example : Feasible two [0,2,1,3,4] ∧ EndChoice two 0 1 [0,2,1,3,4] := by decide +kernel
example : Feasible two [1,0,2,3,4] ∧ EndChoice two 0 1 [1,0,2,3,4] := by decide +kernel
example : cost two [0,2,1,3,4] = costFrom two 0 [0,2,1,3,4] :=
  cost_eq_costFrom (by decide +kernel)

/-- Write a marker on a blank tape, move to the left, and halt. -/
def writer : TM.Machine := ⟨2, 0, fun q _ =>
  if q == 0 then some ⟨1, .mark, .left⟩ else none⟩

example : TM.run writer 0 ⟨writer.start, [], []⟩ = none := rfl
example : TM.run writer 1 ⟨writer.start, [], []⟩ =
    some ⟨⟨1, by decide⟩, [], [.blank, .mark]⟩ := rfl
example : TM.output ([1,0] : Order 2) = [.zero, .one, .one, .zero, .mark] :=
  by decide +kernel

end Gamma.Examples
