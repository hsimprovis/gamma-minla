import SmallEstimate

/-! The forward implication retains the full quarter-gap, less only the
point error. This lets the graph construction use the midpoint directly. -/
namespace Gamma.Reduction.Small
variable {n : Nat}

/-- An internal edge can pay for deleting one endpoint at the scaled reward. -/
private theorem prune_scaled (es : List (IS.Edge n)) (s : List (Fin n)) (hd : s.Nodup)
    (hw : ∀ e ∈ es, unit n ≤ e.w) :
    ∃ t, t.Sublist s ∧ IS.Independent es t ∧
      unit n * s.length ≤ unit n * t.length + IS.penalty es s := by
  induction es with
  | nil => exact ⟨s, .refl _, by simp [IS.Independent], by simp [IS.penalty]⟩
  | cons e es ih =>
    obtain ⟨t, ht, hi, hl⟩ := ih (fun x hx => hw x (List.mem_cons.mpr (.inr hx)))
    have he := hw e (by simp)
    have hp : IS.penalty (e :: es) s =
        (if IS.Internal e s then e.w else 0) + IS.penalty es s := by
      simp only [IS.penalty, List.map_cons, List.sum_cons]
    by_cases hr : IS.Internal e t
    · have hre : IS.Internal e s := ⟨ht.subset hr.1, ht.subset hr.2⟩
      refine ⟨t.erase e.u, List.erase_sublist.trans ht, ?_, ?_⟩
      · intro f hf hu
        rcases List.mem_cons.mp hf with heq | hf
        · subst f
          exact (ht.nodup hd).not_mem_erase hu.1
        · exact hi f hf ⟨List.erase_subset hu.1, List.erase_subset hu.2⟩
      · have len := List.length_pos_of_mem hr.1
        have eq : t.length = (t.erase e.u).length + 1 := by
          rw [List.length_erase_of_mem hr.1]
          omega
        rw [eq, Nat.mul_add, Nat.mul_one] at hl
        rw [hp, if_pos hre]
        omega
    · refine ⟨t, ht, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hr
        · exact hi f hf
      · rw [hp]
        omega

private theorem select_score (g : Graph n) (s : List (Fin n)) (hs : s.Nodup) :
    ∃ r : Nat → Bool, scaledScore (weighted g) (select n r) = scaledScore (weighted g) s := by
  let r := fun i => if h : i < n then decide ((⟨i,h⟩ : Fin n) ∈ s) else false
  have eq (i : Fin n) : i ∈ select n r ↔ i ∈ s := by simp [r, i.isLt]
  have hd : (select n r).Nodup := (nodup_vertices n).filter _
  have pp : (select n r).Perm s := by
    apply List.perm_iff_count.mpr
    intro i
    simp [hd.count, hs.count, eq]
  have pen : IS.penalty (weighted g) (select n r) = IS.penalty (weighted g) s := by
    simp [IS.penalty,IS.Internal,eq]
  exact ⟨r,by simp [scaledScore,pp.length_eq,pen]⟩

theorem point_bounds (g : Graph n) (k : Nat) (hn : 0<n) (hk : k≤n)
    (hs : (pairs g).length ≤ n) (hspan : ∀ i j, (i,j) ∈ pairs g → unit n ≤ j-i) :
    let E := pairs g
    let gs := groups (points n E)
    let b := target n k E
    (independentYes g k → ∃ v, Copies.attainable (W .L) (W .R) gs v ∧
      v + M n E * quarter n ≤ b + epsilon n E) ∧
    (Copies.attainable (W .L) (W .R) gs b → independentYes g k) := by
  dsimp only
  rw [independent_spec]
  let E := pairs g
  let B : Int := Small.base n E
  let m : Int := Small.M n E
  let Q : Int := Small.quarter n
  let u : Int := Small.unit n
  let ε : Int := Small.epsilon n E
  have small : epsilon n E < M n E*quarter n := epsilon_lt g hs
  have sep : ε < m*Q := by simpa only [ε,m,Q,Int.natCast_mul] using Int.ofNat_lt.mpr small
  have hm : 0 ≤ m*16 := Int.mul_nonneg (Int.natCast_nonneg _) (by decide)
  have scale : m*16*u = 2*(m*Q) := by
    simp only [u,Q,quarter,Int.natCast_mul, Int.cast_ofNat_Int]
    grind
  have targ : (target n k E : Int) = B - m*16*(u*k) + m*Q := by
    rw [target_int g k hk]
    simp only [half, Int.natCast_mul, Int.cast_ofNat_Int, B, m, E, u, Q]
    grind
  constructor
  · rintro ⟨s,hd,hi,yes⟩
    obtain ⟨r,hr⟩ := select_score g s hd
    obtain ⟨f,hf⟩ := Geo.upper g r
    let v := Copies.energy (W .L) (W .R) (Geo.labeled n E f)
    refine ⟨v, ⟨_, Geo.labeledCounts n E f, Nat.le_refl _⟩, ?_⟩
    have yes' : u*k ≤ scaledScore (weighted g) s := by
      simp only [scaledScore, IS.penalty_zero hi, Int.natCast_zero, Int.mul_zero, Int.sub_zero]
      exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr yes) (Int.natCast_nonneg _)
    have mul := Int.mul_le_mul_of_nonneg_left yes' hm
    rw [modelSum_eq,hr,← Geo.labeledEnergy] at hf
    change (v:Int) ≤ B - m*16*scaledScore (weighted g) s + ε at hf
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul]
    change (v:Int) + m*Q ≤ (target n k E:Int)+ε
    omega
  · intro ha
    obtain ⟨f,hf⟩ := (Geo.attainable_iff g _).mp ha
    obtain ⟨r,hr⟩ := Geo.lower g hn hs k f hf
    let s := select n r
    have hw (e : IS.Edge n) (he : e ∈ weighted g) : unit n ≤ e.w := by
      rw [((weighted_spec g e).mp he).2.2]
      apply hspan
      rw [← weighted_pairs]
      exact List.mem_map.mpr ⟨e,he,rfl⟩
    have hd : s.Nodup := (nodup_vertices n).filter _
    obtain ⟨t,ht,hi,hl⟩ := prune_scaled (weighted g) s hd hw
    refine ⟨t,ht.nodup hd,hi,?_⟩
    rw [modelSum_eq] at hr
    change B - m*16*scaledScore (weighted g) s - ε ≤ Geo.price n E f at hr
    change Geo.price n E f ≤ (target n k E:Int) at hf
    rw [targ] at hf
    apply Classical.byContradiction
    intro contra
    have bound : unit n * (t.length + 1) ≤ unit n * k :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at bound
    have le : scaledScore (weighted g) s + u ≤ u*k := by
      unfold scaledScore u
      rw [← Int.natCast_mul, ← Int.natCast_mul]
      omega
    have mul := Int.mul_le_mul_of_nonneg_left le hm
    rw [Int.mul_add] at mul
    omega

end Gamma.Reduction.Small
