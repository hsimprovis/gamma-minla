import Cut
import LayoutPhysical

/-! A cut through a special middle yields a labeling within the physical cost. -/
namespace Gamma.Reduction.Layout
open Transfer Expand
local notation "T" => Transfer.total
local notation "P" => Transfer.pairs
variable {I : Instance} {p : Order I.size}

private theorem phys_excess (hp : Feasible I.graph p) (hg : Good I) (s : Sides I)
    (i j : MiddleIndex I) :
    phys hp s i j = sharedID I i j +
      excess (frame hp) (pt I i) (pt I j) (rank I p i) (rank I p j) := by
  have hi := mid_legal hp i (qBound hg i) (jBound hg i)
  have hj := mid_legal hp j (qBound hg j) (jBound hg j)
  change phys hp s i j = sharedID I i j + (phys hp s i j - sharedID I i j)
  symm
  apply Nat.add_sub_of_le
  simp only [phys]
  split
  · exact pair_lower hi hj
  · rw [shared_sym]
    exact pair_lower hj hi

/-- Special-special pairs have no excess. Each remaining pair occurs once
in the ordinary sum or in the sum over special positions. -/
private theorem pair_cut_cost (hp : Feasible I.graph p) {K : Nat} (hc : classified I K)
    (s : Sides I) :
    let l := (others I K).map (entry I p s)
    let zs := (specials I K).map (rank I p)
    P (phys hp s) (allIds I) = P (sharedID I) (allIds I) +
      (ordinaryExcess (frame hp) l + T (specialExcess (frame hp) l) zs) := by
  let l := (others I K).map (entry I p s)
  let zs := (specials I K).map (rank I p)
  have ho : P (phys hp s) (others I K) = P (sharedID I) (others I K) +
      ordinaryExcess (frame hp) l := by
    unfold ordinaryExcess l
    rw [pm, ← pairs_add]
    exact pairs_mem _ _ _ (fun i _ j _ => phys_excess hp (good_of_classified hc) s i j)
  have hm :
      T (fun i => T (fun z => phys hp s z i) (specials I K)) (others I K) =
      T (fun i => T (fun z => sharedID I z i) (specials I K)) (others I K) +
        T (specialExcess (frame hp) l) zs := by
    rw [← Counting.total_swap, ← Counting.total_swap (sharedID I), tm, ← total_add]
    apply total_congr
    intro z hz
    unfold specialExcess l
    rw [tm, ← total_add]
    apply total_congr
    intro i _
    rw [phys_sym, shared_sym, phys_excess hp (good_of_classified hc)]
    rw [hc.1 z (mem_special hz)]
    rfl
  dsimp only
  rw [pairPart I K, pairPart I K (sharedID I), samePairs hp hc, ho, hm]
  dsimp only [l,zs]
  omega

theorem physical_lower_cut (hp : Feasible I.graph p) {K : Nat} (hc : classified I K)
    (hk : K ≤ Reduction.total I.middles) {B : Nat} (hm : 2*B*I.A ≤ K) (hpos : 0 < K)
    (hpad : ∀ i ∈ others I K, 2*(pt I i).q ≤ I.A ∧ 2*(pt I i).j ≤ I.A)
    (hfib : ∀ k : Nat,
      T (fun i => if (pt I i).q = k then 1 else 0) (others I K) ≤ B ∧
      T (fun i => if (pt I i).j = k then 1 else 0) (others I K) ≤ B) :
    ∃ s : Sides I, expandedBase I K + energyID I K s ≤ cost I.graph p := by
  -- The sums use only points and positions. The cut supplies the actual labels.
  let t : Sides I := fun _ => .L
  let l := (others I K).map (entry I p t)
  let zs := (specials I K).map (rank I p)
  have hg := good_of_classified hc
  have valid : ∀ v ∈ l, ordinary I.A v.pt ∧ legalAt (frame hp) v.pt v.pos := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact ⟨hc.2 i (mem_other hi), mid_legal hp i (qBound hg i) (jBound hg i)⟩
  have ord : l.Pairwise (fun a b => a.pos ≠ b.pos) := by
    have nd : (others I K).Nodup := (nodup_vertices _).drop
    exact List.pairwise_map.mpr (nd.imp (fun h e => h (rank_inj hp e)))
  have hz : ∀ z ∈ zs, legalAt (frame hp) (center I.A) z := by
    intro z h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rw [← hc.1 i (mem_special hi)]
    exact mid_legal hp i (qBound hg i) (jBound hg i)
  have len : zs.length = K := by simp [zs,specials,allIds,hk]
  have pad : ∀ a ∈ l, 2*a.pt.q ≤ I.A ∧ 2*a.pt.j ≤ I.A := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact hpad i hi
  have hf : boundedFibers l B := by
    intro k
    unfold l
    rw [tm, tm]
    exact hfib k
  obtain ⟨z,_,hcut⟩ := exists_good_cut (f:=frame hp) (B:=B) l zs valid ord hz
    (by omega) (by rw [len]; exact hm) pad hf
  let s : Sides I := fun i => cutSide z (rank I p i)
  refine ⟨s, ?_⟩
  have he : energyID I K s = cutEnergy z l := by
    unfold cutEnergy l
    rw [pm]
    rfl
  have hsingle := (single_classified hp t hk hc).1
  rw [identity hp t hg, pair_cut_cost hp hc t, he]
  unfold expandedBase
  dsimp only [l,zs] at hcut ⊢
  omega

#print axioms physical_lower_cut

end Gamma.Reduction.Layout
