import LayoutSetup
import DimBase

/-!
# A seven-cycle obstruction in every nonempty reduction

The local, A and C copies at center zero have strictly increasing source
prefix lengths and strictly decreasing sink prefix lengths. Two boundary
sources and two boundary sinks complete an obstruction on seven vertices.
-/

namespace Gamma.Dim
open Reduction Reduction.Layout Reduction.Size
open Classical

variable {n : Nat}

/-- A positive block retains a copy after scaling and inserting the special block. -/
theorem expandedMiddle (I : Instance) {bs : List Block} {t : Nat} {head p : Block}
    (he : I.middles = head :: bs.map (fun c => {c with count := t * c.count}))
    (ht : 0 < t) (hp : p ∈ bs) (hc : 0 < p.count) :
    ∃ u, I.vertex u = .middle p.q p.j := by
  let scale := fun c : Block => {c with count := t * c.count}
  have hm : scale p ∈ I.middles := by
    rw [he]
    exact List.mem_cons.mpr (.inr (List.mem_map_of_mem (f := scale) hp))
  have hpos : 0 < (scale p).count := Nat.mul_pos ht hc
  have hv : point p ∈ Expand.blocks I.middles := by
    apply List.mem_flatMap.mpr
    exact ⟨scale p, hm, List.mem_replicate.mpr ⟨Nat.ne_of_gt hpos, rfl⟩⟩
  rw [← pt_list I] at hv
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hv
  refine ⟨mid I i, ?_⟩
  rw [vertex_mid I, hi]
  rfl

private theorem incompatible {a b : Prop} (h : a → b → False) :
    (if a then 1 else 0) + (if b then 1 else 0) ≤ 1 := by
  by_cases ha : a
  · simp [ha, show ¬ b from h ha]
  · by_cases hb : b <;> simp [ha, hb]

/-- Adjacent events around the cycle are incompatible. Their seven inequalities
count each event twice, so one extension realizes at most three events. -/
private theorem cycleBound {g : Graph n} {u v w s s' t t' : Fin n}
    (sv : Arc g s v) (ut : Arc g u t) (st : Arc g s' t) (sw : Arc g s' w)
    (vt : Arc g v t') (ut' : Arc g u t') (sw' : Arc g s w)
    (xs : List (Ext g)) :
    hits xs u s + hits xs v u + hits xs t v + hits xs v s' +
    hits xs w v + hits xs t' w + hits xs w u ≤ 3 * xs.length := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have tri {a b c : Fin n} (ab : e.lt a b) (bc : e.lt b c) (ca : Arc g c a) :=
      e.irrefl a (e.trans ab (e.trans bc (e.arc ca)))
    have h₁ := incompatible (a := e.lt u s) (b := e.lt v u) (fun h k => tri k h sv)
    have h₂ := incompatible (a := e.lt v u) (b := e.lt t v) (fun h k => tri k h ut)
    have h₃ := incompatible (a := e.lt t v) (b := e.lt v s') (fun h k => tri h k st)
    have h₄ := incompatible (a := e.lt v s') (b := e.lt w v) (fun h k => tri k h sw)
    have h₅ := incompatible (a := e.lt w v) (b := e.lt t' w) (fun h k => tri k h vt)
    have h₆ := incompatible (a := e.lt t' w) (b := e.lt w u) (fun h k => tri h k ut')
    have h₇ := incompatible (a := e.lt w u) (b := e.lt u s) (fun h k => tri h k sw')
    simp only [hits_cons, List.length_cons]
    omega

private theorem seven {g : Graph n} {u v w s s' t t' : Fin n}
    (us : Inc g u s) (vu : Inc g v u) (tv : Inc g t v) (vs : Inc g v s')
    (wv : Inc g w v) (tw : Inc g t' w) (wu : Inc g w u)
    (sv : Arc g s v) (ut : Arc g u t) (st : Arc g s' t) (sw : Arc g s' w)
    (vt : Arc g v t') (ut' : Arc g u t') (sw' : Arc g s w) :
    Lower g ∧ Path3 g := by
  refine ⟨?_, s, v, t', sv, vt⟩
  intro xs k hk
  have sum := cycleBound sv ut st sw vt ut' sw' xs
  have h₁ := hk _ _ us
  have h₂ := hk _ _ vu
  have h₃ := hk _ _ tv
  have h₄ := hk _ _ vs
  have h₅ := hk _ _ wv
  have h₆ := hk _ _ tw
  have h₇ := hk _ _ wu
  omega

private theorem incByVertex {I : Instance} {a b : Fin I.size}
    (h : I.vertex a ≠ I.vertex b ∧
      joins (I.vertex a) (I.vertex b) = false ∧ joins (I.vertex b) (I.vertex a) = false) :
    Inc I.graph a b :=
  ⟨fun he => h.1 (congrArg I.vertex he), Bool.eq_false_iff.mp h.2.1, Bool.eq_false_iff.mp h.2.2⟩

/-- The boundary frames for a strictly increasing q and decreasing j triple. -/
theorem triple {I : Instance} {u v w : Fin I.size} {a b c x y z : Nat}
    (hu : I.vertex u = .middle a x) (hv : I.vertex v = .middle b y)
    (hw : I.vertex w = .middle c z) (hab : a < b) (hbc : b < c)
    (hzy : z < y) (hyx : y < x) (hb : b < I.A) (hy : y < I.A) :
    Lower I.graph ∧ Path3 I.graph := by
  apply seven (u := u) (v := v) (w := w)
    (s := src I ⟨a, by omega⟩) (s' := src I ⟨b, hb⟩)
    (t := snk I ⟨y, hy⟩) (t' := snk I ⟨z, by omega⟩)
  all_goals try apply incByVertex
  all_goals simp [Arc, Instance.graph, fromVertices, hu, hv, hw, joins] <;> omega

/-- Choose the three witnesses at center zero before expanding any blocks. -/
private theorem firstCore (E : Edges) (b : Nat) (bs : List Block)
    (hm : ∀ p ∈ core n E 0, p ∈ bs) :
    Lower (transfer (U n + 2) b bs).graph ∧ Path3 (transfer (U n + 2) b bs).graph := by
  have hL : 10 ≤ L n := by
    have hp : 0 < (n+1)^4 := Nat.pow_pos (Nat.zero_lt_succ n)
    unfold L
    omega
  have hU : U n = n * L n + 2 * L n := Nat.add_mul _ _ _
  have hM : 0 < M n E := by
    unfold M
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.zero_lt_succ _))
      (Nat.pow_pos (Nat.zero_lt_succ _))) (Nat.zero_lt_succ _)
  have hh : 0 < h n E 0 := by unfold h; omega
  have get (i j count : Nat) (hp : node n i (n * L n + j) count ∈ core n E 0)
      (hc : 0 < count) :
      ∃ u, (transfer (U n + 2) b bs).vertex u =
        .middle (i + 1) (U n + 1 - (n * L n + j)) :=
    expandedMiddle _ (t := D (U n + 2) bs) rfl (Nat.zero_lt_succ _) (hm _ hp) hc
  obtain ⟨u,hu⟩ := get 5 0 _ (by simp [core]) hh
  obtain ⟨v,hv⟩ := get 6 2 (2 * M n E) (by simp [core]) (by omega)
  obtain ⟨w,hw⟩ := get 8 8 _ (by simp [core]) hM
  have ha : (transfer (U n + 2) b bs).A = U n + 2 := rfl
  apply triple hu hv hw <;> omega

/-- Every nonempty reduction contains the seven-cycle obstruction and
a chain of three elements. The threshold does not affect the graph. -/
theorem lower (g : Graph n) (k : Nat) (hn : 0 < n) (_hk : k ≤ n) :
    Lower (reduction g k).graph ∧ Path3 (reduction g k).graph := by
  unfold reduction reduceEdges
  dsimp only
  apply firstCore (n := n) (pairs g)
  intro p hp
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hn, hp⟩)

end Gamma.Dim
