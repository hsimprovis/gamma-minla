import SmallSchedules

/-! Mathematical fields of the two output instances. Unit job data are implicit. -/
namespace Gamma.Reduction.Binary
open Schedule

abbrev Rows := List (List Bool)

def matrix {n : Nat} (g : Graph n) : Rows :=
  (List.finRange n).map fun u => (List.finRange n).map (g u)

structure Outputs where
  size : Nat
  forward : Rows
  reverse : Rows
  data : List Nat
  arrangement : Nat
  schedule : Nat

def expected (I : Instance) : Outputs :=
  ⟨I.size, matrix I.graph, matrix (Dim.dual I.graph),
   (List.finRange I.size).map (load I.graph), I.threshold, bound I⟩

end Gamma.Reduction.Binary
