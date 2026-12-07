import LayoutPairs
import CountingSingle

/-! Full directed arc-length inequalities for the expanded, indexed graph. -/
namespace Gamma.Reduction.Layout
open Transfer Expand
local notation "T" => Transfer.total
local notation "P" => Transfer.pairs
variable {I : Instance} {p : Order I.size}

def expandedArcs (I : Instance) :=
  I.A^2 + T (fun i => (pt I i).q + (pt I i).j) (allIds I)

def expandedBase (I : Instance) (K : Nat) :=
  expandedArcs I + (I.A^3-I.A^2) + K*(2*I.A^2-I.A) + P (sharedID I) (allIds I)

private theorem identity (hp : Feasible I.graph p) (s : Sides I) (hg : Good I) :
    cost I.graph p = expandedArcs I + (I.A^3-I.A^2) +
      T (Counting.one (frame hp)) ((sortedIds I p).map (entry I p s)) +
      P (phys hp s) (allIds I) := by
  have h := arrangement_cost hp s (sortedIds I p) (orderBy_perm _)
    (List.pairwise_map.mpr (sorted_strict hp)) (qBound hg) (jBound hg)
  dsimp only at h
  rw [phys_sum] at h
  have he : Counting.numArcs (frame hp) ((sortedIds I p).map (entry I p s)) = expandedArcs I := by
    unfold Counting.numArcs expandedArcs
    rw [tm]
    exact congrArg (I.A^2 + ·) (tp (orderBy_perm _) _)
  rw [he] at h
  exact h

theorem physical_lower (hp : Feasible I.graph p) {K : Nat} (hc : classified I K)
    (hk : K ≤ Reduction.total I.middles) (hm : (Reduction.total I.middles-K)*I.A ≤ K) :
    expandedBase I K + energyID I K (pick hp) ≤ cost I.graph p := by
  have hh : (others I K).length * I.A ≤ (specials I K).length := by
    simpa [others,specials,allIds,Nat.min_eq_left hk] using hm
  have h₁ := (single_classified hp (pick hp) hk hc).1
  have h₂ := pair_lower_total hp hc hh
  rw [identity hp (pick hp) (good_of_classified hc)]
  unfold expandedBase
  omega

theorem physical_upper {K : Nat} (hc : classified I K)
    (hk : K ≤ Reduction.total I.middles) (s : Sides I) :
    cost I.graph (canonical I s) ≤ expandedBase I K + energyID I K s +
      5*(Reduction.total I.middles-K)*I.A^2 := by
  let hp := canonical_feasible (good_of_classified hc) s
  have h₁ := (single_classified hp s hk hc).2
  rw [identity hp s (good_of_classified hc),pair_upper_total hc s]
  unfold expandedBase
  omega

end Gamma.Reduction.Layout
