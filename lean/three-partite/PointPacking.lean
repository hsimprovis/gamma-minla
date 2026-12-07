import PointDecision
import LayoutPhysical

namespace Gamma.Reduction
open Expand Transfer Layout

private def expanded (A : Nat) (bs : List Block) :=
  bs.map (fun b => {b with count := D A bs * b.count})
def family (A : Nat) (bs : List Block) := (groups bs).map (Copies.scale (D A bs))
abbrev centerCount (A : Nat) (bs : List Block) := D A bs * Reduction.total bs * A

theorem family_spread (A : Nat) (bs : List Block) :
    (spread (family A bs)).map Prod.fst = blocks (expanded A bs) := by
  rw [spread_map]
  simp only [family,groups,Copies.counts,List.map_map,Function.comp_def,expanded,blocks,List.flatMap_map]
  rfl

theorem packing_tail {I : Instance} {A b : Nat} {bs : List Block} (hI : I=transfer A b bs)
    (map_pts : (allIds I).map (pt I) = blocks I.middles) :
    (others I (centerCount A bs)).map (pt I) = (spread (family A bs)).map Prod.fst := by
  unfold others
  rw [List.map_drop,map_pts,hI,family_spread]
  change (List.replicate (centerCount A bs) (center A) ++ blocks (expanded A bs)).drop
    (centerCount A bs) = blocks (expanded A bs)
  simp

private theorem chooseSides {α : Type} [DecidableEq α] (pts : α → Point) (xs : List α)
    (hs : xs.Nodup) (ys : List Mark) (hp : ys.map Prod.fst = xs.map pts) :
    ∃ s : α → Side, xs.map (fun t => (pts t, s t)) = ys := by
  induction xs generalizing ys with
  | nil =>
    have := congrArg List.length hp
    have hy : ys = [] := by simpa using this
    exact ⟨fun _ => .L,by rw [hy]; rfl⟩
  | cons a xs ih =>
    have ⟨ha, hn⟩ := List.nodup_cons.mp hs
    cases ys with
    | nil => simp at hp
    | cons u ys =>
      obtain ⟨p,t⟩ := u
      obtain ⟨hx,hy⟩ := List.cons.inj hp
      obtain ⟨s,he⟩ := ih hn ys hy
      refine ⟨fun b => if b=a then t else s b,?_⟩
      rw [List.map_cons,← he]
      simp only [ite_true, List.cons.injEq]
      refine ⟨Prod.ext hx.symm rfl,?_⟩
      apply List.map_congr_left
      intro b hb
      have : b ≠ a := by rintro rfl; contradiction
      simp [this]

theorem pack_both {I : Instance} {K : Nat} {gs : List (Copies.Group Point)}
    (h : (others I K).map (pt I) = (spread gs).map Prod.fst) :
    (∀ s : Sides I, ∃ t, Copies.counts t = Copies.counts gs ∧
      Copies.energy (W .L) (W .R) t = energyID I K s) ∧
    (∀ t, Copies.counts t = Copies.counts gs → ∃ s : Sides I,
      energyID I K s = Copies.energy (W .L) (W .R) t) := by
  have em (s : Sides I) : energyID I K s =
      Transfer.pairs pe ((others I K).map (fun i => (pt I i,s i))) := by
    rw [pm]; rfl
  constructor
  · intro s
    let ms := (others I K).map (fun i => (pt I i,s i))
    have hm : ms.map Prod.fst = (spread gs).map Prod.fst := by
      simpa [ms,List.map_map,Function.comp_def] using h
    obtain ⟨t,ht,perm⟩ := compress gs ms hm
    refine ⟨t,ht,?_⟩
    rw [← spread_energy, em]
    exact pp perm.symm pe (fun a b => penalty_symm ..)
  · intro t ht
    have hx : (spread t).map Prod.fst = (others I K).map (pt I) := by
      rw [h,spread_map,spread_map,ht]
    obtain ⟨s,he⟩ := chooseSides (pt I) (others I K) ((nodup_vertices _).drop) (spread t) hx
    exact ⟨s,by rw [em,he,spread_energy]⟩

theorem ordinary_points (g : Graph n) (b : Block) (hb : b ∈ points n (pairs g)) :
    ordinary (Size.U n+2) (point b) := by
  rw [← Geo.actual] at hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hw,hh⟩ := Geo.coordinates g t ht
  simp [Geo.blk,point,Size.node,ordinary]
  omega

end Gamma.Reduction
