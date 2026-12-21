import PinWitness
import PinnedSingle

/-! Tight witnesses at every core site control the one-middle contribution. -/
namespace Gamma.Reduction.Layout
open Transfer Expand
local notation "T" => Transfer.total
variable {I : Instance} {p : Order I.size}

private theorem one_decompose (hp : Feasible I.graph p) {K : Nat} (hc : classified I K)
    (hk : K ≤ Reduction.total I.middles) (s : Sides I) :
    T (Counting.one (frame hp)) ((sortedIds I p).map (entry I p s)) =
      K*(2*I.A^2-I.A) +
      T (fun i => Counting.one (frame hp) (entry I p s i)) (others I K) := by
  let g := fun i => Counting.one (frame hp) (entry I p s i)
  have sp : T g (specials I K) = K*(2*I.A^2-I.A) := by
    have hh : T g (specials I K) =
        T (fun _ => 2*I.A^2-I.A) (specials I K) := by
      apply total_congr
      intro i hi
      have hg := good_of_classified hc
      exact Counting.one_special (frame hp) (entry I p s i) (hc.1 i (mem_special hi))
        (mid_legal hp i (qBound hg i) (jBound hg i)) (frame_injs hp).1 (frame_injs hp).2
    rw [hh,total_const]
    simp [specials,allIds,hk]
  have per : (sortedIds I p).Perm (specials I K ++ others I K) := by
    simpa [specials,others,allIds] using orderBy_perm (rank I p)
  rw [tm, tp per, Counting.total_append, sp]

theorem pinned_lower (hp : Feasible I.graph p) {K : Nat} (hc : classified I K)
    (hk : K ≤ Reduction.total I.middles) {B : Nat} (hm : B * (I.A / 2) ≤ K) (hpos : 0 < K)
    (hpad : ∀ i ∈ others I K, 2*(pt I i).q ≤ I.A ∧ 2*(pt I i).j ≤ I.A)
    (hfib : ∀ k : Nat,
      T (fun i => if (pt I i).q = k then 1 else 0) (others I K) ≤ B ∧
      T (fun i => if (pt I i).j = k then 1 else 0) (others I K) ≤ B)
    {W : Nat} {site : Point → Option Nat} (hw : W ≤ K) (hpins : Pinned I K W site)
    (hcost : cost I.graph p < expandedBase I K + W^2/8) :
    ∃ s : Sides I, expandedBase I K + energyID I K s + pinBase I K site ≤ cost I.graph p := by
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
  obtain ⟨z,hzmem,hcut⟩ := exists_good_cut (f:=frame hp) (B:=B) l zs valid ord hz
    (by omega) (by rw [len]; exact hm) pad hf
  let s : Sides I := fun i => cutSide z (rank I p i)
  refine ⟨s, ?_⟩
  have he : energyID I K s = cutEnergy z l := by
    unfold cutEnergy l
    rw [pm]
    rfl
  have exactCost : cost I.graph p = expandedBase I K +
      T (fun i => Counting.one (frame hp) (entry I p t i)) (others I K) +
      ordinaryExcess (frame hp) l + T (specialExcess (frame hp) l) zs := by
    rw [identity hp t hg, one_decompose hp hc hk t, pair_cut_cost hp hc t]
    unfold expandedBase
    dsimp only [l,zs]
    omega
  have low : T (specialExcess (frame hp) l) zs < W^2/8 := by omega
  have cheap : cutEnergy z l < W^2/8 := by omega
  have oneLow : pinBase I K site ≤
      T (fun i => Counting.one (frame hp) (entry I p t i)) (others I K) := by
    apply total_mono
    intro i hi
    unfold singleBase
    cases e : site (pt I i) with
    | none => exact Nat.zero_le _
    | some r =>
      obtain ⟨⟨tq,qt,tj,jt⟩,x,y,nx,ny,inv,hx,hy⟩ := hpins i hi r e
      have witness := pin_witness valid (hz z hzmem) hz (show W ≤ zs.length by omega)
        low cheap nx ny inv (by unfold l; rw [tm]; exact hx) (by unfold l; rw [tm]; exact hy)
      obtain ⟨a,ha,na,la⟩ := witness .L
      obtain ⟨d,hd,nd,ld⟩ := witness .R
      have sp : Counting.SrcPin (frame hp) r :=
        ⟨a.pos,a.pt.q,na.1,na.2.1,la,(valid a ha).2.1⟩
      have sn : Counting.SnkPin (frame hp) r :=
        ⟨d.pos,d.pt.j,nd.2.2.1,nd.2.2.2,ld,(valid d hd).2.2⟩
      have h := Counting.pinned_lower (frame hp) (entry I p t i) r
        (frame_injs hp).1 (frame_injs hp).2 (mid_legal hp i (qBound hg i) (jBound hg i))
        (qBound hg i) (jBound hg i) tq qt tj jt sp sn
      change Counting.pinnedBase (frame hp).A r - 1024*(frame hp).A ≤ _
      omega
  omega

theorem pinned_upper {K : Nat} (hc : classified I K)
    (hk : K ≤ Reduction.total I.middles) (s : Sides I)
    {W : Nat} {site : Point → Option Nat} (hpins : Pinned I K W site) :
    cost I.graph (canonical I s) ≤ expandedBase I K + energyID I K s +
      pinBase I K site + pinErr I K site := by
  let hg := good_of_classified hc
  let hp := canonical_feasible hg s
  have h₁ : T (fun i => Counting.one (frame hp) (entry I (canonical I s) s i)) (others I K) ≤
      pinBase I K site + pinErr I K site := by
    unfold pinBase pinErr
    rw [← total_add]
    apply total_mono
    intro i hi
    unfold singleBase singleErr
    cases e : site (pt I i) with
    | none =>
      exact Nat.le_trans (Counting.one_bound (frame hp) (entry I (canonical I s) s i)
        (qBound hg i) (jBound hg i)) (Nat.le_add_left _ _)
    | some r =>
      obtain ⟨tq,qt,tj,jt⟩ := (hpins i hi r e).1
      have h := Counting.pinned_upper (frame hp) (entry I (canonical I s) s i) r
        (frame_injs hp).1 (frame_injs hp).2 (mid_legal hp i (qBound hg i) (jBound hg i))
        (qBound hg i) (jBound hg i) tq qt tj jt
        (canonical_locked hg s i (hc.2 i (mem_other hi)))
      change _ ≤ Counting.pinnedBase (frame hp).A r - 1024*(frame hp).A + 2048*(frame hp).A
      omega
  rw [identity hp s hg, one_decompose hp hc hk s, pair_upper_total hc s]
  unfold expandedBase
  omega

#print axioms pinned_lower
#print axioms pinned_upper

end Gamma.Reduction.Layout
