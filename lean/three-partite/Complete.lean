import PointPacking
import LayoutSetup

/-! Correctness of both directions of the decision reduction. -/

namespace Gamma.Reduction
open Layout Transfer

theorem sandwich_of_ordinary (A b : Nat) (bs : List Block)
    (h : ∀ v ∈ bs, ordinary A (point v)) : Sandwich A b bs := by
  let I := transfer A b bs
  let K := centerCount A bs
  have hc : classified I K := classified_transfer h
  have hn : Reduction.total I.middles = K + D A bs * Reduction.total bs := total_actual _ _ _
  have hk : K ≤ Reduction.total I.middles := by omega
  have hm : (Reduction.total I.middles-K)*I.A ≤ K := by
    rw [hn,Nat.add_sub_cancel_left]
    exact Nat.le_refl _
  have packed := pack_both (I:=I) (K:=K) (gs:=family A bs) (packing_tail (I:=I) rfl (pt_list I))
  have hb : expandedBase I K = base A b bs := base_actual _ _ _
  have hs : 5*(Reduction.total I.middles-K)*I.A^2 = slack A bs := by
    rw [hn,Nat.add_sub_cancel_left]; rfl
  constructor
  · intro p hp
    obtain ⟨t,ht,he⟩ := packed.1 (pick hp)
    refine ⟨t,ht,?_⟩
    have hl := physical_lower hp hc hk hm
    rw [hb,← he] at hl
    exact hl
  · intro t ht
    obtain ⟨s,he⟩ := packed.2 t ht
    refine ⟨canonical I s,canonical_feasible (good_of_classified hc) s,?_⟩
    have hh := physical_upper hc hk s
    rw [he,hb,hs] at hh
    exact hh

theorem arrangement_bounds : ArrangementBounds := by
  intro n k g _ _
  exact sandwich_of_ordinary _ _ _ (ordinary_points g)

theorem correct : Correct := compose point_equivalence arrangement_bounds

#print axioms correct

end Gamma.Reduction
