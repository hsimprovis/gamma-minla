import SmallData
import LayoutCut
import PointPacking

/-! Relate scaled point assignments to layouts of the direct reduction. -/
namespace Gamma.Reduction.Small
open Layout Expand

private theorem packing (A b t : Nat) (bs : List Block) :
    let I := transfer A b t bs
    (others I (t*total bs*A)).map (pt I) =
      (spread ((groups bs).map (Copies.scale t))).map Prod.fst := by
  intro I
  let K := t*total bs*A
  let tail := bs.map (fun p => {p with count := t*p.count})
  have hs : (spread ((groups bs).map (Copies.scale t))).map Prod.fst = blocks tail := by
    rw [spread_map]
    simp only [groups, Copies.counts, List.map_map, Function.comp_def, tail, blocks,
      List.flatMap_map]
    rfl
  unfold others
  rw [List.map_drop, pt_list, hs]
  change (List.replicate K (Transfer.center A) ++ blocks tail).drop K = blocks tail
  simp

theorem threshold (A b t : Nat) (bs : List Block) :
    let I := transfer A b t bs
    I.threshold = expandedBase I (t*total bs*A) + t^2*b := by
  intro I
  have h₁ : Transfer.total (fun i => (pt I i).q + (pt I i).j) (allIds I) =
      (I.middles.map (fun c => (c.q+c.j)*c.count)).sum := by
    have h := tb I.middles (fun p => p.q+p.j)
    rw [← pt_list, tm] at h
    simpa [point, Nat.mul_comm] using h
  have h₂ : Transfer.pairs (sharedID I) (allIds I) = pairConstant I.middles := by
    have h := pb I.middles
    rw [← pt_list, pm] at h
    exact h
  unfold expandedBase expandedArcs
  rw [h₁, h₂]
  rfl

theorem arrange (A b t : Nat) (bs : List Block)
    (h : ∀ v ∈ bs, Transfer.ordinary A (point v)) (hpos : 0 < t*total bs*A) :
    let gs := (groups bs).map (Copies.scale t)
    let I := transfer A b t bs
    (Copies.attainable (W .L) (W .R) gs (t^2*b - 5*(t*total bs)*A^2) →
      5*(t*total bs)*A^2 ≤ t^2*b → decisionYes I) ∧
    (decisionYes I → Copies.attainable (W .L) (W .R) gs (t^2*b)) := by
  intro gs I
  let K := t*total bs*A
  have hc : classified I K := classified_transfer h
  have hn : total I.middles = K + t*total bs := total_actual _ _ _ _
  have hk : K ≤ total I.middles := by omega
  have hm : (total I.middles-K)*I.A = K := by rw [hn, Nat.add_sub_cancel_left]; rfl
  have packed := pack_both (I:=I) (K:=K) (gs:=gs) (packing A b t bs)
  have hb : I.threshold = expandedBase I K + t^2*b := threshold A b t bs
  constructor
  · rintro ⟨u, hu, he⟩ hslack
    obtain ⟨s, hs⟩ := packed.2 u hu
    refine ⟨canonical I s, canonical_feasible (good_of_classified hc) s, ?_⟩
    have upper := physical_upper hc hk s
    rw [hs, hn, Nat.add_sub_cancel_left, show I.A = A from rfl] at upper
    rw [hb]
    omega
  · rintro ⟨p, hp, hcost⟩
    obtain ⟨s, lower⟩ := physical_lower_cut hp hc hk hm hpos
    obtain ⟨u, hu, he⟩ := packed.1 s
    refine ⟨u, hu, ?_⟩
    rw [he]
    rw [hb] at hcost
    exact Nat.le_of_add_le_add_left (Nat.le_trans lower hcost)

end Gamma.Reduction.Small
