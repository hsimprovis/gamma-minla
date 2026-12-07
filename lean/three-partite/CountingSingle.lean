import CountingActual
import LayoutSum

namespace Gamma.Reduction.Layout
open Gamma.Transfer Gamma.Transfer.Counting

theorem single_classified {I : Instance} {p : Order I.size} (hp : Feasible I.graph p)
    (s : Sides I) {K : Nat} (hk : K ≤ Reduction.total I.middles)
    (hc : classified I K) :
    let z := K*(2*I.A^2-I.A)
    let t := Transfer.total (one (frame hp)) ((sortedIds I p).map (entry I p s))
    z ≤ t ∧ t ≤ z + 5*(Reduction.total I.middles-K)*I.A^2 := by
  let g := fun i => one (frame hp) (entry I p s i)
  have sp : Transfer.total g (specials I K) = K*(2*I.A^2-I.A) := by
    have hh : Transfer.total g (specials I K) =
        Transfer.total (fun _ => 2*I.A^2-I.A) (specials I K) := by
      apply total_congr
      intro i hi
      have hg := good_of_classified hc
      exact one_special (frame hp) (entry I p s i) (hc.1 i (mem_special hi))
        (mid_legal hp i (qBound hg i) (jBound hg i)) (frame_injs hp).1 (frame_injs hp).2
    rw [hh,total_const]
    simp [specials,allIds,hk]
  have hh : Transfer.total g (others I K) ≤ (Reduction.total I.middles-K)*(5*I.A^2) := by
    have hg := good_of_classified hc
    have hb := total_bound (others I K) g (5*I.A^2) (fun i _ =>
      one_bound (frame hp) (entry I p s i) (qBound hg i) (jBound hg i))
    simpa [others,allIds] using hb
  have per : (sortedIds I p).Perm (specials I K ++ others I K) := by
    simpa [specials,others,allIds] using orderBy_perm (rank I p)
  have eq := total_perm per g
  rw [total_append,sp] at eq
  dsimp only
  rw [total_map]
  change _ ≤ Transfer.total g _ ∧ Transfer.total g _ ≤ _
  rw [eq]
  constructor
  · omega
  · apply Nat.add_le_add_left
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

end Gamma.Reduction.Layout
