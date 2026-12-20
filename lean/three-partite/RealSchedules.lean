import RealTime
import IdleTime
import SmallSchedules

/-!
# Arbitrary real start times on one machine

A schedule specifies a feasible permutation and one real start time per job.
The machine is initially available at zero. At every step the next start
must be at least the preceding finish. Thus gaps of any real length are
allowed, and the processing times and weights remain natural numbers.
-/
namespace Gamma.Schedule
open Transfer Transfer.Counting
open RealTime (ofNat)

variable {n : Nat} {s : Order n} {p : Fin n → Nat} {t : Fin n → RealTime}

def realFinish (p : Fin n → Nat) (t : Fin n → RealTime) (v : Fin n) : RealTime :=
  t v + ofNat (p v)

def realFits (p : Fin n → Nat) (t : Fin n → RealTime) : RealTime → Order n → Prop
  | _, [] => True
  | ready, v :: vs => ready ≤ t v ∧ realFits p t (realFinish p t v) vs

def realTotal (f : Fin n → RealTime) : Order n → RealTime
  | [] => ofNat 0
  | v :: vs => f v + realTotal f vs

def realObjective (p w : Fin n → Nat) (t : Fin n → RealTime) : RealTime :=
  realTotal (fun v => (realFinish p t v).scale (w v)) (List.finRange n)

def yesReal (g : Graph n) (p w : Fin n → Nat) (b : Nat) : Prop :=
  ∃ s t, Feasible g s ∧ realFits p t (ofNat 0) s ∧ realObjective p w t ≤ ofNat b

private theorem realFits_nat {u : Fin n → Nat} {r : Nat} (h : fits p u r s) :
    realFits p (fun v => ofNat (u v)) (ofNat r) s := by
  induction s generalizing r with
  | nil => exact True.intro
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := h
    refine ⟨RealTime.ofNat_le.mpr ha, ?_⟩
    simpa only [finish, RealTime.ofNat_add, realFinish] using ih hs

private theorem realTotal_nat (f : Fin n → Nat) (l : Order n) :
    realTotal (fun v => ofNat (f v)) l = ofNat (total f l) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [realTotal, ih, total, RealTime.ofNat_add]

theorem realObjective_nat (p w u : Fin n → Nat) :
    realObjective p w (fun v => ofNat (u v)) = ofNat (timedObjective p w u) := by
  simp only [realObjective, realFinish, ← RealTime.ofNat_add, RealTime.scale_nat,
    realTotal_nat, timedObjective, finish]

/-- The integer clock of a packed schedule stays below the real clock. -/
private theorem earlyStart_le_real {ready : RealTime} {r : Nat}
    (hr : ofNat r ≤ ready) (ht : realFits p t ready s) (v : Fin n) (hv : v ∈ s) :
    ofNat (r + earlyStart p s v) ≤ t v := by
  induction s generalizing r ready with
  | nil => simp at hv
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := ht
    have h := RealTime.le_trans hr ha
    by_cases e : a = v
    · subst v
      simpa [earlyStart, pos, total] using h
    · have hnext : ofNat (r + p a) ≤ realFinish p t a := by
        rw [RealTime.ofNat_add]
        exact RealTime.add_mono h (RealTime.le_refl _)
      have eq : earlyStart p (a :: s) v = p a + earlyStart p s v := by
        simp [earlyStart, pos, List.idxOf_cons, cond_eq_if, e, total]
      rw [eq, ← Nat.add_assoc]
      exact ih hnext hs ((List.mem_cons.mp hv).resolve_left (Ne.symm e))

theorem completion_le_real (hs : s.Perm (List.finRange n))
    (ht : realFits p t (ofNat 0) s) (v : Fin n) :
    ofNat (completion p s v) ≤ realFinish p t v := by
  have h := earlyStart_le_real (RealTime.le_refl _) ht v (hs.mem_iff.mpr (mem_vertices v))
  rw [Nat.zero_add] at h
  rw [← finish_early hs, finish, RealTime.ofNat_add]
  exact RealTime.add_mono h (RealTime.le_refl _)

private theorem realTotal_mono {f g : Fin n → RealTime} (h : ∀ v, f v ≤ g v) (l : Order n) :
    realTotal f l ≤ realTotal g l := by
  induction l with
  | nil => exact RealTime.le_refl _
  | cons a l ih => exact RealTime.add_mono (h a) ih

theorem compress_real (hs : s.Perm (List.finRange n))
    (ht : realFits p t (ofNat 0) s) (w : Fin n → Nat) :
    ofNat (objective p w s) ≤ realObjective p w t := by
  rw [objective, ← realTotal_nat, realObjective]
  apply realTotal_mono
  intro v
  rw [← RealTime.scale_nat]
  exact RealTime.scale_mono (completion_le_real hs ht v) _

theorem yes_iff_real (g : Graph n) (p w : Fin n → Nat) (b : Nat) :
    yes g p w b ↔ yesReal g p w b := by
  constructor
  · intro h
    obtain ⟨s, u, hs, hu, hb⟩ := (yes_iff_idle g p w b).mp h
    exact ⟨s, _, hs, realFits_nat hu, by rw [realObjective_nat]; exact RealTime.ofNat_le.mpr hb⟩
  · rintro ⟨s, t, hs, ht, hb⟩
    exact ⟨s, hs, RealTime.ofNat_le.mp (RealTime.le_trans (compress_real hs.1 ht w) hb)⟩

#print axioms compress_real
#print axioms yes_iff_real

end Gamma.Schedule

namespace Gamma.Reduction.Small
open Schedule

/-- Both scheduling reductions allow initial and intermediate real idle time. -/
theorem both_real {n : Nat} (g : Graph n) (k : Nat) (hn : 0 < n) (hk : k ≤ n)
    (hs : (pairs g).length ≤ n) (hspan : ∀ i j, (i,j) ∈ pairs g → unit n ≤ j-i) :
    let I := reduction g k
    let h := I.graph
    let v := load h
    let b := bound I
    I.size ≤ cSize * (1+n)^5 ∧
    Restricted h ∧ Restricted (Dim.dual h) ∧
    (∀ i, 1 ≤ v i ∧ v i ≤ 2 * I.size - 1) ∧
    b ≤ 2 * I.size^3 ∧
    (independentYes g k ↔ yesReal h ones v b) ∧
    (independentYes g k ↔ yesReal (Dim.dual h) v ones b) := by
  obtain ⟨sz, a, d, nums, cap, w, u⟩ := both g k hn hk hs hspan
  exact ⟨sz, a, d, nums, cap, w.trans (yes_iff_real _ _ _ _),
    u.trans (yes_iff_real _ _ _ _)⟩

#print axioms both_real

end Gamma.Reduction.Small
