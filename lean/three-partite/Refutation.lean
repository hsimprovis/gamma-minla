import Bounds
import Paths

namespace Gamma.Example

theorem freeLower {p : Order 15} (hp : Feasible graph p) : 226 ≤ cost graph p := by
  rw [cost_eq_costFrom hp]
  have h := certified (by decide +kernel) freeCheck (path_of_feasible hp)
  have start : (bounds false).get 0 = 226 := by decide +kernel
  rwa [start] at h

theorem endLower {p : Order 15} (hp : Feasible graph p) (he : EndChoice graph 0 1 p) :
    227 ≤ cost graph p := by
  rw [cost_eq_costFrom hp]
  have h := certified (by decide +kernel) endCheck (path_of_end hypotheses hp he)
  have start : (bounds true).get 0 = 227 := by decide +kernel
  rwa [start] at h

theorem optimalBest : Optimal graph best := by
  refine ⟨witness.1, fun _ hp => ?_⟩
  rw [witness.2]
  exact freeLower hp

end Gamma.Example

namespace Gamma
open Example

theorem twoSourceConjecture_false : ¬ TwoSourceConjecture := by
  intro conjecture
  obtain ⟨p, ⟨hp, optimal⟩, he⟩ := conjecture 15 graph 0 1 hypotheses
  have hi := optimal Example.best witness.1
  have lo := endLower hp he
  rw [witness.2] at hi
  omega

#print axioms twoSourceConjecture_false
#print axioms optimalBest
#print axioms endWitness
end Gamma
