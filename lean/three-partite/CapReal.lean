import CapObjective
import RealTime

/-! Real start times. Every ordered pair of distinct jobs must respect
nonoverlap. The proof compresses an arbitrary real schedule, including
initial idle time, to the integral predecessor sums of its extension. -/

namespace Cap.Windows
open Gamma.Schedule
open RealTime (ofNat)
variable {m d : Nat} {W : Windows m d}

def jobs (m d : Nat) : List (Job m d) :=
  (List.finRange m).map Sum.inl ++ (List.finRange d).map Sum.inr

private theorem allJobs (i : Job m d) : i ∈ jobs m d := by
  have h {n : Nat} (v : Fin n) : v ∈ List.finRange n := List.mem_ofFn.mpr ⟨v,rfl⟩
  cases i <;> simp [jobs,h]

private theorem sumJobs (f : Job m d → Int) : tot (jobs m d) f = jSum f := by
  have app (l r : List Int) : (l ++ r).sum = l.sum + r.sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,Int.add_assoc]
  simp [tot,jobs,jSum,sum,List.map_map,Function.comp_def,app]

private theorem sumMonotone (f g : Job m d → Int) (h : ∀ i, f i ≤ g i) :
    jSum f ≤ jSum g := by
  rw [← sumJobs,← sumJobs]
  exact tmono fun i _ => h i

private theorem sumZero {f : Job m d → Int} (h : ∀ i, f i = 0) : jSum f = 0 := by
  simp [jSum,h,sconst]

private theorem sumNonneg {f : Job m d → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ jSum f := by
  have hh := sumMonotone (fun _ => 0) f h
  simpa [sumZero (f:=fun _ : Job m d => 0) (fun _ => rfl)] using hh

namespace Ext
variable (E : W.Ext) {p : Job m d → Int}
noncomputable def start (p : Job m d → Int) (j : Job m d) :=
  jSum (fun i => E.prev i j * p i)

theorem start_nonneg (hp : ∀ i, 1 ≤ p i) (j : Job m d) : 0 ≤ E.start p j := by
  apply sumNonneg
  intro i
  exact Int.mul_nonneg (by unfold prev; split <;> omega) (by have := hp i; omega)

open Classical in
private theorem preceding (i k : Job m d) :
    E.prev k i + (if i = k then 1 else 0) = if E.lt k i ∨ i = k then 1 else 0 := by
  classical
  by_cases h : i = k
  · subst k; simp [prev,E.irrefl]
  · simp [prev,h]

theorem completion_sum (p : Job m d → Int) (i : Job m d) :
    E.completion p i = jSum (fun k =>
      (E.prev k i + (if i = k then 1 else 0))*p k) := by
  have he (k : Job m d) :
      (E.prev k i + (if i = k then 1 else 0))*p k =
        E.prev k i*p k + p i * (if i = k then 1 else 0) := by
    by_cases h : i = k <;> simp [h, Int.add_mul]
  simp only [he,jPlus,jScale,diagJob,Int.mul_one,completion]
  omega

theorem fits_packed (hp : ∀ i, 1 ≤ p i) {i j : Job m d} (h : E.lt i j) :
    E.completion p i ≤ E.start p j := by
  classical
  rw [E.completion_sum]
  apply sumMonotone
  intro k
  apply Int.mul_le_mul_of_nonneg_right _ (show 0 ≤ p k by have := hp k; omega)
  rw [E.preceding]
  unfold prev
  have ht : E.lt k i → E.lt k j := fun hki => E.trans hki h
  split <;> split <;> grind

/-- A finite predecessor set has a greatest member if nonempty. -/
private theorem lastBefore (j : Job m d) (l : List (Job m d)) :
    (∀ i ∈ l, ¬E.lt i j) ∨
    (∃ i, E.lt i j ∧ ∀ k ∈ l, E.lt k j → E.lt k i ∨ i = k) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : E.lt x j
    · right
      rcases ih with h | ⟨i,hi,hk⟩
      · refine ⟨x,hx,?_⟩
        intro k hmem hj
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact .inr rfl
        · exact False.elim (h k hm hj)
      · by_cases hxi : E.lt x i ∨ i = x
        · refine ⟨i,hi,?_⟩
          intro k hmem hj
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact hxi
          · exact hk k hm hj
        · have hix := (E.total (show i ≠ x from fun he => hxi (.inr he))).resolve_right
            (fun h => hxi (.inl h))
          refine ⟨x,hx,?_⟩
          intro k hmem hj
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact .inr rfl
          rcases hk k hm hj with hki | rfl
          · exact .inl (E.trans hki hix)
          · exact .inl hix
    · rcases ih with h | ⟨i,hi,hk⟩
      · left; simpa [hx] using h
      · exact .inr ⟨i,hi,by
          intro k hm hj
          exact hk k ((List.mem_cons.mp hm).resolve_left (by rintro rfl; contradiction)) hj⟩

def FitsReal (p : Job m d → Int) (t : Job m d → RealTime) : Prop :=
  (∀ j, ofNat 0 ≤ t j) ∧
  ∀ i j, E.lt i j → t i + ofNat (p i).toNat ≤ t j

theorem compress (hp : ∀ i, 1 ≤ p i) {t : Job m d → RealTime} (ht : E.FitsReal p t)
    (j : Job m d) : ofNat (E.start p j).toNat ≤ t j := by
  classical
  suffices ∀ n i, (E.start p i).toNat = n → ofNat n ≤ t i from this _ j rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    rcases E.lastBefore i (jobs m d) with hn | ⟨k,hk,hl⟩
    · have hz : E.start p i = 0 := sumZero fun x => by simp [prev,hn x (allJobs x)]
      rw [← hi,hz]
      exact ht.1 i
    · have hs : E.start p i = E.completion p k := by
        rw [E.completion_sum]
        unfold start
        apply congrArg jSum
        funext x
        rw [E.preceding]
        have he : E.lt x i ↔ E.lt x k ∨ k = x := by
          refine ⟨hl x (allJobs x),?_⟩
          rintro (h | rfl)
          · exact E.trans h hk
          · exact hk
        simp [prev,he]
      have hh : E.start p i = p k + E.start p k := hs
      have := E.start_nonneg hp k
      have := hp k
      have hsmall : (E.start p k).toNat < n := by omega
      rw [show n = (E.start p k).toNat + (p k).toNat by omega, RealTime.ofNat_add]
      exact RealTime.le_trans (RealTime.add_mono (ih _ hsmall k rfl) (RealTime.le_refl _))
        (ht.2 k i hk)
end Ext

def realSum (f : Job m d → RealTime) : List (Job m d) → RealTime
  | [] => ofNat 0
  | i :: l => f i + realSum f l

def realObjective (p w : Job m d → Int) (t : Job m d → RealTime) :=
  realSum (fun i => (t i + ofNat (p i).toNat).scale (w i).toNat) (jobs m d)

def YesReal (V : Windows m d) (p w : Job m d → Int) (b : Int) :=
  ∃ (E : V.Ext) (t : Job m d → RealTime), E.FitsReal p t ∧
    realObjective p w t ≤ ofNat b.toNat

private theorem realSum_mono {f g : Job m d → RealTime} (h : ∀ i, f i ≤ g i)
    (l : List (Job m d)) : realSum f l ≤ realSum g l := by
  induction l with
  | nil => exact RealTime.le_refl _
  | cons a l ih => exact RealTime.add_mono (h a) ih

private theorem realSum_int (f : Job m d → Int) (h : ∀ i, 0 ≤ f i)
    (l : List (Job m d)) :
    realSum (fun i => ofNat (f i).toNat) l = ofNat (tot l f).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := tmono (l:=l) (f:=fun _ => 0) (g:=f) (fun i _ => h i)
    rw [tconst,Int.mul_zero] at ht
    have := h a
    rw [realSum,ih,← RealTime.ofNat_add]
    change _ = ofNat (f a + tot l f).toNat
    congr 1
    omega

namespace Ext
variable (E : W.Ext) {p w : Job m d → Int}

noncomputable def packed (p : Job m d → Int) (j : Job m d) := ofNat (E.start p j).toNat

theorem packed_fits (hp : ∀ i, 1 ≤ p i) : E.FitsReal p (E.packed p) := by
  refine ⟨fun i => RealTime.ofNat_le.mpr (Nat.zero_le _),?_⟩
  intro i j hij
  have hh := E.fits_packed hp hij
  change p i + E.start p i ≤ _ at hh
  have := hp i
  have := E.start_nonneg hp i
  rw [packed,packed,← RealTime.ofNat_add]
  exact RealTime.ofNat_le.mpr (by omega)

theorem packed_eq (hp : ∀ i, 1 ≤ p i) (hw : ∀ i, 1 ≤ w i) :
    realObjective p w (E.packed p) = ofNat (E.objective p w).toNat := by
  have h (i : Job m d) : 0 ≤ E.completion p i := by
    have := hp i
    have := E.start_nonneg hp i
    change 0 ≤ p i + E.start p i
    omega
  have eq (i : Job m d) :
      (E.packed p i + ofNat (p i).toNat).scale (w i).toNat =
      ofNat (w i * E.completion p i).toNat := by
    have := hp i
    have := E.start_nonneg hp i
    have hh : (E.start p i).toNat + (p i).toNat = (E.completion p i).toNat := by
      change _ = (p i + E.start p i).toNat
      omega
    rw [packed,← RealTime.ofNat_add,hh,RealTime.scale_nat,
      Int.toNat_mul (by have := hw i; omega) (h i)]
  unfold realObjective objective
  simp only [eq]
  rw [← sumJobs]
  exact realSum_int _ (fun i => Int.mul_nonneg (by have := hw i; omega) (h i)) _

theorem packed_better (hp : ∀ i, 1 ≤ p i) (w : Job m d → Int)
    {t : Job m d → RealTime} (ht : E.FitsReal p t) :
    realObjective p w (E.packed p) ≤ realObjective p w t := by
  apply realSum_mono
  intro i
  exact RealTime.scale_mono (RealTime.add_mono (E.compress hp ht i) (RealTime.le_refl _)) _
end Ext

theorem yes_real_iff (W : Windows m d) (p w : Job m d → Int) (b : Int)
    (hp : ∀ i, 1 ≤ p i) (hw : ∀ i, 1 ≤ w i) (hb : 0 ≤ b) :
    (∃ E : W.Ext, E.objective p w ≤ b) ↔ W.YesReal p w b := by
  constructor
  · rintro ⟨E,h⟩
    refine ⟨E,E.packed p,E.packed_fits hp,?_⟩
    rw [E.packed_eq hp hw]
    exact RealTime.ofNat_le.mpr (by omega)
  · rintro ⟨E,t,ht,h⟩
    have hh := RealTime.le_trans (E.packed_better hp w ht) h
    rw [E.packed_eq hp hw] at hh
    have := RealTime.ofNat_le.mp hh
    exact ⟨E,by omega⟩

end Cap.Windows
