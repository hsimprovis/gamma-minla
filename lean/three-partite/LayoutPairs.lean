import LayoutSum
import Counting
namespace Gamma.Reduction.Layout
open Transfer Expand
local notation "T" => Transfer.total
local notation "P" => Transfer.pairs
variable {I : Instance} {p : Order I.size}

private theorem pairs_add (l : List α) (f g : α → α → Nat) :
    P (fun i j => f i j + g i j) l = P f l + P g l := by
  induction l <;> simp_all [Transfer.pairs,total_add] <;> omega

private theorem pairs_mem (l : List α) (f g : α → α → Nat)
    (h : ∀ i ∈ l, ∀ j ∈ l, f i j = g i j) : P f l = P g l := by
  apply pairs_congr
  induction l with
  | nil => simp
  | cons i l ih =>
    exact List.pairwise_cons.mpr ⟨fun j hj => h i (by simp) j (by simp [hj]),
      ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))⟩

private theorem pairPart (I : Instance) (K : Nat) (f : MiddleIndex I → MiddleIndex I → Nat) :
    P f (allIds I) = P f (specials I K) +
      T (fun i => T (fun z => f z i) (specials I K)) (others I K) + P f (others I K) := by
  have h : specials I K ++ others I K = allIds I := List.take_append_drop _ _
  rw [← Counting.total_swap,← pa,h]

private theorem samePairs (hp : Feasible I.graph p) {K : Nat} (hc : classified I K) (s : Sides I) :
    P (phys hp s) (specials I K) = P (sharedID I) (specials I K) :=
  pairs_mem _ _ _ (fun i hi j hj => central_pair hp (good_of_classified hc) s i j
    (hc.1 i (mem_special hi)) (hc.1 j (mem_special hj)))

private theorem lowerOrd (hp : Feasible I.graph p) {K : Nat} (hc : classified I K) :
    let s := pick hp
    let F := fun i => fee (frame hp) (entry I p s i)
    P (sharedID I) (others I K) + energyID I K s ≤
      P (phys hp s) (others I K) + (others I K).length * T F (others I K) := by
  let s := pick hp
  let F := fun i => fee (frame hp) (entry I p s i)
  let R := fun i j => sharedID I i j + penID I s i j
  have chk (i j : MiddleIndex I) (hi : ordinary I.A (pt I i)) (hj : ordinary I.A (pt I j))
      (hij : rank I p i < rank I p j) :
      R i j ≤ phys hp s i j + F i + F j := by
    have h := need_bound (frame hp) (pick_sound hp i hi) (pick_sound hp j hj) hij
    simpa only [R,F,s,need,entry,sharedID,penID,phys,if_pos hij] using h
  have cmp (i j : MiddleIndex I) (hi : ordinary I.A (pt I i)) (hj : ordinary I.A (pt I j)) :
      R i j ≤ phys hp s i j + F i + F j := by
    rcases Nat.lt_trichotomy (rank I p i) (rank I p j) with h | h | h
    · exact chk i j hi hj h
    · have he := rank_inj hp h
      subst j
      have ht := mid_legal hp i (Nat.le_of_lt hi.2.1) (Nat.le_of_lt hi.2.2.2)
      have hh := pair_lower ht ht
      simp only [phys, Nat.lt_irrefl, if_false, actual, entry, R,sharedID,penID,samePoint,Nat.add_zero]
      omega
    · have ht := chk j i hj hi h
      have hr : R i j = R j i := by unfold R penID; rw [shared_sym,penalty_symm]
      rw [hr,phys_sym]
      omega
  have aux (xs : List (MiddleIndex I)) (hx : ∀ i ∈ xs, ordinary I.A (pt I i)) :
      xs.Pairwise (fun i j => R i j ≤ phys hp s i j + F i + F j) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      exact List.pairwise_cons.mpr ⟨fun j hj => cmp i j (hx i (by simp)) (hx j (by simp [hj])),
        ih (fun j hj => hx j (by simp [hj]))⟩
  have h := pairs_charge (aux (others I K) (fun i hi => hc.2 i (mem_other hi)))
  simpa only [R,pairs_add,energyID] using h

private theorem cross_lower (hp : Feasible I.graph p) {K : Nat} (hc : classified I K)
    (hk : (others I K).length * I.A ≤ (specials I K).length) :
    let s := pick hp
    let F := fun i => fee (frame hp) (entry I p s i)
    T (fun i => T (fun z => sharedID I z i) (specials I K)) (others I K) +
      (others I K).length * T F (others I K) ≤
    T (fun i => T (fun z => phys hp s z i) (specials I K)) (others I K) := by
  let Z := specials I K
  let O := others I K
  let s := pick hp
  let zs := Z.map (rank I p)
  have hz (z : Nat) (hz : z ∈ zs) : legalAt (frame hp) (center I.A) z := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    rw [← hc.1 i (mem_special hi)]
    exact mid_legal hp i (qBound (good_of_classified hc) i) (jBound (good_of_classified hc) i)
  have low (i : MiddleIndex I) (hi : i ∈ O) :
      T (fun z => sharedID I z i) Z + O.length * fee (frame hp) (entry I p s i) ≤
      T (fun z => phys hp s z i) Z := by
    have h := fee_covered (frame hp) (zs:=zs) (m:=O.length)
      (show _ ≤ zs.length by simpa [zs,Z,O,frame] using hk) hz
      (pick_sound hp i (hc.2 i (mem_other hi)))
    have he : T (fun z => sharedID I z i) Z = Z.length * shared (pt I i) (center I.A) := by
      rw [← total_const]
      apply total_congr
      intro z hz
      rw [shared_sym]
      simp [sharedID,hc.1 z (mem_special hz)]
    have he' : T (fun z => phys hp s z i) Z = T (withCenter (frame hp) (entry I p s i)) zs := by
      rw [tm]
      exact total_congr (fun z hz => center_mix hp s z i (hc.1 z (mem_special hz)))
    rw [he,he']
    simpa [zs,entry,s] using h
  have h := total_mono (l:=O) low
  simpa only [total_add,total_mul] using h

theorem pair_lower_total (hp : Feasible I.graph p) {K : Nat} (hc : classified I K)
    (hk : (others I K).length * I.A ≤ (specials I K).length) :
    P (sharedID I) (allIds I) + energyID I K (pick hp) ≤ P (phys hp (pick hp)) (allIds I) := by
  have h₁ := lowerOrd hp hc
  have h₂ := cross_lower hp hc hk
  dsimp only at h₁ h₂
  rw [pairPart I K, pairPart I K (phys hp (pick hp)), samePairs hp hc]
  omega

theorem pair_upper_total {K : Nat} (hc : classified I K) (s : Sides I) :
    let hp := canonical_feasible (good_of_classified hc) s
    P (phys hp s) (allIds I) = P (sharedID I) (allIds I) + energyID I K s := by
  let hg := good_of_classified hc
  let p := canonical I s
  let hp := canonical_feasible hg s
  let Z := specials I K
  let O := others I K
  have mixed (z i : MiddleIndex I) (hz : z ∈ Z) (hi : i ∈ O) :
      phys hp s z i = sharedID I z i := by
    have hz' := hc.1 z (mem_special hz)
    have ho := hc.2 i (mem_other hi)
    rw [center_mix hp s z i hz',shared_sym]
    have hl := mid_legal hp z (qBound hg z) (jBound hg z)
    rw [hz'] at hl
    have h := locked_center_exact (f:=frame hp) ho (canonical_locked hg s i ho) hl
    simpa only [sharedID,hz',withCenter,entry,rank,frame,p] using h.symm
  have compare (i j : MiddleIndex I) (hi : ordinary I.A (pt I i)) (hj : ordinary I.A (pt I j))
      (hrt : rank I p i < rank I p j) :
      phys hp s i j = sharedID I i j + penID I s i j := by
    simpa only [phys,if_pos hrt,sharedID,penID,need,entry,p,hp] using
      (canonical_exact hg s i j hi hj hrt).symm
  have outerEq : P (phys hp s) O = P (sharedID I) O + P (penID I s) O := by
    rw [← pairs_add]
    apply pairs_mem
    intro i hi j hj
    have ho := hc.2 i (mem_other hi)
    have ho' := hc.2 j (mem_other hj)
    rcases Nat.lt_trichotomy (rank I p i) (rank I p j) with h | h | h
    · exact compare i j ho ho' h
    · have he := rank_inj hp h
      subst j
      have hl := mid_legal hp i (qBound hg i) (jBound hg i)
      have hq := count_all hl.1
      have hj := count_all hl.2
      simp only [phys,Nat.lt_irrefl,if_false,actual,pairCount,entry,before,after,
        sharedID,penID,samePoint,shared,Nat.min_self,Nat.add_zero,hq,hj]
    · rw [phys_sym,shared_sym]
      unfold penID
      rw [penalty_symm]
      exact compare j i ho' ho h
  have crossEq : T (fun i => T (fun z => phys hp s z i) Z) O =
      T (fun i => T (fun z => sharedID I z i) Z) O :=
    total_congr (fun i hi => total_congr (fun z hz => mixed z i hz hi))
  change P (phys hp s) _ = _
  rw [pairPart I K (phys hp s),pairPart I K (sharedID I),samePairs hp hc, crossEq,outerEq]
  unfold energyID O Z at *
  omega

end Gamma.Reduction.Layout
