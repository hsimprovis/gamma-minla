import LayoutKeys
import LayoutPartition
namespace Gamma.Reduction.Layout
open Transfer

def entry (I : Instance) (p : Order I.size) (s : Sides I) (i : MiddleIndex I) : Entry :=
  ⟨pt I i, pos p (mid I i), s i⟩

theorem qBound {I : Instance} (hg : Good I) (i : MiddleIndex I) : (pt I i).q ≤ I.A := by
  rcases hg i with h | h
  · simp [h,center]
  · exact Nat.le_of_lt h.2.1

theorem jBound {I : Instance} (hg : Good I) (i : MiddleIndex I) : (pt I i).j ≤ I.A := by
  rcases hg i with h | h
  · simp [h,center]
  · exact Nat.le_of_lt h.2.2.2

def pick {I : Instance} {p : Order I.size} (hp : Feasible I.graph p) : Sides I :=
  fun i => if before (frame hp) (pos p (mid I i)) I.A = (pt I i).q then .L else .R

theorem pick_sound {I : Instance} {p : Order I.size} (hp : Feasible I.graph p) (i : MiddleIndex I)
    (ho : ordinary I.A (pt I i)) : sound (frame hp) (entry I p (pick hp) i) := by
  refine ⟨ho,mid_legal hp i (Nat.le_of_lt ho.2.1) (Nat.le_of_lt ho.2.2.2),?_⟩
  simp only [entry, pick]
  split <;> simp_all [locked,frame]

private theorem count_eq {f g : Nat → Prop} [DecidablePred f] [DecidablePred g]
    (k : Nat) (h : ∀ i, i < k → (f i ↔ g i)) : count f k = count g k :=
  Nat.le_antisymm (count_implies (fun i hi => (h i hi).mp))
    (count_implies (fun i hi => (h i hi).mpr))

theorem rank_before {I : Instance} (hg : Good I) (s : Sides I) (i : MiddleIndex I)
    (k : Nat) (hk : k ≤ I.A) :
    before (frame (canonical_feasible hg s)) (pos (canonical I s) (mid I i)) k =
    before (grid I.A (width I) (width_pos I)) (key I s (mid I i)) k := by
  apply count_eq
  intro a ha
  have hl : a < I.A := by omega
  simpa only [frame,dif_pos hl,key_src] using canonical_compare hg s (src I ⟨a,hl⟩) (mid I i)

theorem rank_after {I : Instance} (hg : Good I) (s : Sides I) (i : MiddleIndex I)
    (k : Nat) (hk : k ≤ I.A) :
    after (frame (canonical_feasible hg s)) (pos (canonical I s) (mid I i)) k =
    after (grid I.A (width I) (width_pos I)) (key I s (mid I i)) k := by
  apply count_eq
  intro a ha
  have hl : a < I.A := by omega
  simpa only [frame,dif_pos hl,key_snk] using canonical_compare hg s (mid I i) (snk I ⟨a,hl⟩)

theorem canonical_locked {I : Instance} (hg : Good I) (s : Sides I) (i : MiddleIndex I)
    (ho : ordinary I.A (pt I i)) :
    locked (frame (canonical_feasible hg s)) (pt I i) (pos (canonical I s) (mid I i)) (s i) := by
  obtain ⟨_,k,_,hk,he⟩ := ordinary_grid hg s i ho
  have h := (canonical_point ho (s i) (width_pos I) (by unfold offset; omega) hk).2
  change key I s (mid I i) = place _ _ _ _ _ _ at he
  change locked _ (pt I i) (place I.A (width I) (stride I) (pt I i) (s i) k) (s i) at h
  change key I s (mid I i) = place I.A (width I) (stride I) (pt I i) (s i) k at he
  rw [← he] at h
  cases hs : s i <;> simp only [hs,locked] at h ⊢
  · exact (rank_before hg s i _ (Nat.le_refl _)).trans h
  · exact (rank_after hg s i _ (Nat.le_refl _)).trans h

theorem canonical_exact {I : Instance} (hg : Good I) (s : Sides I) (i j : MiddleIndex I)
    (hi : ordinary I.A (pt I i)) (hj : ordinary I.A (pt I j))
    (hij : pos (canonical I s) (mid I i) < pos (canonical I s) (mid I j)) :
    need (entry I (canonical I s) s i) (entry I (canonical I s) s j) =
      actual (frame (canonical_feasible hg s)) (entry I (canonical I s) s i)
        (entry I (canonical I s) s j) := by
  obtain ⟨_,u,hu,hU,hp⟩ := ordinary_grid hg s i hi
  obtain ⟨_,v,hv,hV,hq⟩ := ordinary_grid hg s j hj
  change key I s (mid I i) = place _ _ _ _ _ _ at hp
  change key I s (mid I j) = place _ _ _ _ _ _ at hq
  have h := (canonical_compare hg s _ _).mp hij
  rw [hp,hq] at h
  have he := canonical_pair (width_pos I) hi hj hv hU hV h
  change shared _ _ + penalty _ _ _ _ = before _ _ _ + after _ _ _
  dsimp only [entry]
  rw [rank_before hg s i _ (qBound hg j), rank_after hg s j _ (jBound hg i),hp,hq]
  exact he

end Gamma.Reduction.Layout
