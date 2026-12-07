import PointEstimate

/-! The threshold equivalence between Independent Set and the concrete
    multiset of integral points, with no hypotheses on intermediate steps. -/
namespace Gamma.Reduction

private theorem select_score (g : Graph n) (s : List (Fin n)) (hs : s.Nodup) :
    ∃ r : Nat → Bool, IS.score (weighted g) (select n r) = IS.score (weighted g) s := by
  let r := fun i => if h : i < n then decide ((⟨i,h⟩ : Fin n) ∈ s) else false
  have eq (i : Fin n) : i ∈ select n r ↔ i ∈ s := by simp [r, i.isLt]
  have hd : (select n r).Nodup := (nodup_vertices n).filter _
  have pp : (select n r).Perm s := by
    apply List.perm_iff_count.mpr
    intro i
    simp [hd.count, hs.count, eq]
  have pen : IS.penalty (weighted g) (select n r) = IS.penalty (weighted g) s := by
    simp [IS.penalty,IS.Internal,eq]
  exact ⟨r,by simp [IS.score,pp.length_eq,pen]⟩

theorem point_equivalence : PointEquivalence := by
  intro n k g hn hk
  rw [Geo.attainable_iff, quadratic_spec]
  let E := pairs g
  let B : Int := Size.base n E
  let M : Int := Size.M n E
  let Q : Int := Size.quarter n
  let H : Int := Size.half n
  let ε : Int := Size.epsilon n E
  have gap : ε < M*Q := by
    simpa only [ε,M,Q,E,Int.natCast_mul] using Int.ofNat_lt.mpr (Size.error_gap g)
  have hs : 0 ≤ M*H := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have he : H = 2*Q := by
    change (Size.half n:Int) = 2*(Size.quarter n:Int)
    rw [(Size.dividers n).2]
    simp
  have scale : M*H = 2*(M*Q) := by rw [he]; ac_rfl
  have targ : (target n k E : Int) = B - M*H*k + M*Q := target_int g k hk
  constructor
  · rintro ⟨s,hd,yes⟩
    obtain ⟨r,hr⟩ := select_score g s hd
    obtain ⟨f,hf⟩ := Geo.upper g r
    refine ⟨f,?_⟩
    have mul := Int.mul_le_mul_of_nonneg_left yes hs
    rw [modelSum_eq,hr] at hf
    change Geo.price n E f ≤ B - M*H*IS.score (weighted g) s + ε at hf
    change Geo.price n E f ≤ (target n k E:Int)
    rw [targ]
    omega
  · rintro ⟨f,hf⟩
    obtain ⟨r,hr⟩ := Geo.lower g hn k f hf
    let s := select n r
    refine ⟨s,(nodup_vertices n).filter _,?_⟩
    rw [modelSum_eq] at hr
    change B - M*H*IS.score (weighted g) s - ε ≤ Geo.price n E f at hr
    change Geo.price n E f ≤ (target n k E:Int) at hf
    rw [targ] at hf
    apply Classical.byContradiction
    intro contra
    have le : IS.score (weighted g) s+1 ≤ k := by omega
    have mul := Int.mul_le_mul_of_nonneg_left le hs
    rw [Int.mul_add,Int.mul_one] at mul
    omega

#print axioms point_equivalence
end Gamma.Reduction
