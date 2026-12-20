import SmallPins
import PinnedMargins
import LayoutCut
import PointPacking

/-! Relate scaled point assignments to layouts of the direct reduction. -/
namespace Gamma.Reduction.Small
open Layout Expand

private theorem packing (A b t : Nat) (bs : List Block) :
    let I := transfer A b t bs
    (others I (t*total bs*512)).map (pt I) =
      (spread ((groups bs).map (Copies.scale t))).map Prod.fst := by
  intro I
  let K := t*total bs*512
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
    I.threshold = expandedBase I (t*total bs*512) + t^2*b + t*reserve A bs := by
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
    (h : ∀ v ∈ bs, Transfer.ordinary A (point v)) (hpos : 0 < t*total bs*512)
    (hpad : ∀ v ∈ bs, 2*v.q ≤ A ∧ 2*v.j ≤ A) {B : Nat}
    (hcap : 2*(t*B)*A ≤ t*total bs*512)
    (hf : ∀ (d : Bool) (k : Nat), (bs.map (fun v =>
      v.count * (if (if d then (point v).q else (point v).j) = k then 1 else 0))).sum ≤ B)
    {w : Nat} (hw : w ≤ t*total bs*512)
    (hpins : Pinned (transfer A b t bs) (t*total bs*512) w indexOf)
    (hcheap : t^2*b + t*reserve A bs < w^2/8) :
    let gs := (groups bs).map (Copies.scale t)
    let I := transfer A b t bs
    (Copies.attainable (W .L) (W .R) gs (t^2*b - t*rawErr A bs) →
      t*rawErr A bs ≤ t^2*b → decisionYes I) ∧
    (decisionYes I → Copies.attainable (W .L) (W .R) gs (t^2*b)) := by
  intro gs I
  let K := t*total bs*512
  have hc : classified I K := classified_transfer h
  have hn : total I.middles = K + t*total bs := total_actual _ _ _ _
  have hk : K ≤ total I.middles := by omega
  let tail := bs.map (fun p => {p with count := t*p.count})
  have heq : (others I K).map (pt I) = blocks tail := by
    unfold others
    rw [List.map_drop,pt_list]
    change (List.replicate K (Transfer.center A) ++ blocks tail).drop K = blocks tail
    simp
  have pad : ∀ i ∈ others I K, 2*(pt I i).q ≤ I.A ∧ 2*(pt I i).j ≤ I.A := by
    intro i hi
    have hr : pt I i ∈ blocks tail := heq ▸ List.mem_map_of_mem (f:=pt I) hi
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    rw [(List.mem_replicate.mp hp).2]
    exact hpad w hw
  have fib (d : Bool) (k : Nat) :
      Transfer.total (fun i => if (if d then (pt I i).q else (pt I i).j) = k then 1 else 0)
        (others I K) ≤ t*B := by
    let f := fun p : Transfer.Point => if (if d then p.q else p.j) = k then 1 else 0
    rw [← tm _ f (pt I), heq, tb]
    change ((bs.map _).map _).sum ≤ _
    simp only [List.map_map,Function.comp_def,point,Nat.mul_assoc]
    rw [← totalSum,Transfer.total_mul]
    apply Nat.mul_le_mul_left
    rw [totalSum]
    exact hf d k
  have packed := pack_both (I:=I) (K:=K) (gs:=gs) (packing A b t bs)
  have hb : I.threshold = expandedBase I K + t^2*b + t*reserve A bs := threshold A b t bs
  have h₁ : pinBase I K indexOf = t*reserve A bs :=
    scaled_sum A b t bs (singleBase A indexOf)
  have h₂ : pinErr I K indexOf = t*rawErr A bs :=
    scaled_sum A b t bs (singleErr A indexOf)
  constructor
  · rintro ⟨u, hu, he⟩ hslack
    obtain ⟨s, hs⟩ := packed.2 u hu
    refine ⟨canonical I s, canonical_feasible (good_of_classified hc) s, ?_⟩
    have upper := pinned_upper hc hk s hpins
    rw [hs, h₁, h₂] at upper
    rw [hb]
    omega
  · rintro ⟨p, hp, hcost⟩
    have low : cost I.graph p < expandedBase I K + w^2/8 := by omega
    obtain ⟨s, lower⟩ := pinned_lower hp hc hk (B:=t*B) hcap hpos pad
      (fun k => ⟨fib true k, fib false k⟩) hw hpins low
    obtain ⟨u, hu, he⟩ := packed.1 s
    refine ⟨u, hu, ?_⟩
    rw [he]
    rw [hb] at hcost
    rw [h₁] at lower
    omega

end Gamma.Reduction.Small
