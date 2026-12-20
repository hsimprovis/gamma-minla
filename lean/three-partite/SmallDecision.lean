import SmallEstimate

/-! The forward implication retains the full quarter-gap, less only the
point error. This lets the graph construction use the midpoint directly. -/
namespace Gamma.Reduction.Small
variable {n : Nat}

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

theorem point_bounds (g : Graph n) (k : Nat) (hn : 0<n) (hk : k≤n) :
    let E := pairs g
    let gs := groups (points n E)
    let b := target n k E
    (independentYes g k → ∃ v, Copies.attainable (W .L) (W .R) gs v ∧
      v + M n E * quarter n ≤ b + epsilon n E) ∧
    (Copies.attainable (W .L) (W .R) gs b → independentYes g k) := by
  dsimp only
  rw [quadratic_spec]
  let E := pairs g
  let B : Int := Small.base n E
  let m : Int := Small.M n E
  let Q : Int := Small.quarter n
  let h : Int := Small.half n
  let ε : Int := Small.epsilon n E
  have small : epsilon n E < M n E*quarter n :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (gap g))
  have sep : ε < m*Q := by simpa only [ε,m,Q,Int.natCast_mul] using Int.ofNat_lt.mpr small
  have hs : 0 ≤ m*h := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have he : h = 2*Q := by
    change (Small.half n:Int) = 2*(Small.quarter n:Int)
    rw [(dividers n).2]
    simp
  have scale : m*h = 2*(m*Q) := by rw [he]; ac_rfl
  have targ : (target n k E : Int) = B - m*h*k + m*Q := target_int g k hk
  constructor
  · rintro ⟨s,hd,yes⟩
    obtain ⟨r,hr⟩ := select_score g s hd
    obtain ⟨f,hf⟩ := Geo.upper g r
    let v := Copies.energy (W .L) (W .R) (Geo.labeled n E f)
    refine ⟨v, ⟨_, Geo.labeledCounts n E f, Nat.le_refl _⟩, ?_⟩
    have mul := Int.mul_le_mul_of_nonneg_left yes hs
    rw [modelSum_eq,hr,← Geo.labeledEnergy] at hf
    change (v:Int) ≤ B - m*h*IS.score (weighted g) s + ε at hf
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul]
    change (v:Int) + m*Q ≤ (target n k E:Int)+ε
    omega
  · intro ha
    obtain ⟨f,hf⟩ := (Geo.attainable_iff g _).mp ha
    obtain ⟨r,hr⟩ := Geo.lower g hn k f hf
    let s := select n r
    refine ⟨s,(nodup_vertices n).filter _,?_⟩
    rw [modelSum_eq] at hr
    change B - m*h*IS.score (weighted g) s - ε ≤ Geo.price n E f at hr
    change Geo.price n E f ≤ (target n k E:Int) at hf
    rw [targ] at hf
    apply Classical.byContradiction
    intro contra
    have le : IS.score (weighted g) s+1 ≤ k := by omega
    have mul := Int.mul_le_mul_of_nonneg_left le hs
    rw [Int.mul_add,Int.mul_one] at mul
    omega

end Gamma.Reduction.Small
