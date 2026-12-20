import Scheduling

/-!
# Removing idle time on one machine

Each job runs uninterrupted from its specified start to its finish. Starts
are nonnegative integer times, and there are no release dates. Feasibility
of the permutation handles precedence. The separate test `fits` permits
arbitrary initial and intermediate idle time.
-/
namespace Gamma.Schedule
open Transfer Transfer.Counting

variable {n : Nat} {s : Order n} {p w t : Fin n → Nat} {ready : Nat}

def finish (p t : Fin n → Nat) (v : Fin n) : Nat := t v + p v

/-- The machine is available at time `ready`. -/
def fits (p t : Fin n → Nat) : Nat → Order n → Prop
  | _, [] => True
  | ready, v :: vs => ready ≤ t v ∧ fits p t (finish p t v) vs

def timedObjective (p w t : Fin n → Nat) : Nat :=
  total (fun v => w v * finish p t v) (List.finRange n)

def yesIdle (g : Graph n) (p w : Fin n → Nat) (b : Nat) : Prop :=
  ∃ s t, Feasible g s ∧ fits p t 0 s ∧ timedObjective p w t ≤ b

/-- The total processing time of the jobs strictly before v. -/
def earlyStart (p : Fin n → Nat) (s : Order n) (v : Fin n) : Nat :=
  total p (s.take (pos s v))

private theorem early_head (p : Fin n → Nat) (s : Order n) (a : Fin n) :
    earlyStart p (a :: s) a = 0 := by
  simp [earlyStart, pos, total]

private theorem early_tail (p : Fin n → Nat) (s : Order n) {a v : Fin n} (h : a ≠ v) :
    earlyStart p (a :: s) v = p a + earlyStart p s v := by
  simp [earlyStart, pos, List.idxOf_cons, cond_eq_if, h, total]

private theorem fits_early_aux (hd : s.Nodup)
    (ht : ∀ v ∈ s, t v = ready + earlyStart p s v) : fits p t ready s := by
  induction s generalizing ready with
  | nil => exact True.intro
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hd
    have h₀ : t a = ready := by simpa [early_head] using ht a (by simp)
    refine ⟨Nat.le_of_eq h₀.symm, ih hs ?_⟩
    intro v hv
    have h : a ≠ v := fun eq => ha (eq.symm ▸ hv)
    rw [ht v (by simp [hv]), early_tail p s h, finish, h₀, Nat.add_assoc]

theorem fits_early (hs : s.Perm (List.finRange n)) (p : Fin n → Nat) :
    fits p (earlyStart p s) 0 s :=
  fits_early_aux (hs.nodup_iff.mpr (nodup_vertices n)) (fun _ _ => by simp)

theorem early_le (ht : fits p t ready s) (v : Fin n) (hv : v ∈ s) :
    ready + earlyStart p s v ≤ t v := by
  induction s generalizing ready with
  | nil => simp at hv
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := ht
    by_cases h : a = v
    · subst v
      simpa [early_head] using ha
    · have h₁ := ih hs ((List.mem_cons.mp hv).resolve_left (Ne.symm h))
      unfold finish at h₁
      rw [early_tail p s h]
      omega

private theorem prefix_eq (hd : s.Nodup) (p : Fin n → Nat) (v : Fin n) (hv : v ∈ s) :
    total (fun u => if pos s u ≤ pos s v then p u else 0) s = earlyStart p s v + p v := by
  induction s with
  | nil => simp at hv
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hd
    rw [total]
    by_cases h : a = v
    · subst v
      have zero : total (fun u => if pos (a :: s) u ≤ pos (a :: s) a then p u else 0) s =
          total (fun _ => 0) s := by
        apply total_congr
        intro u hu
        have hne : a ≠ u := fun eq => ha (eq.symm ▸ hu)
        simp [pos, List.idxOf_cons, cond_eq_if, hne]
      simp [zero, total_const, early_head]
    · have tail : total (fun u => if pos (a :: s) u ≤ pos (a :: s) v then p u else 0) s =
          total (fun u => if pos s u ≤ pos s v then p u else 0) s := by
        apply total_congr
        intro u hu
        have hne : a ≠ u := fun eq => ha (eq.symm ▸ hu)
        simp [pos, List.idxOf_cons, cond_eq_if, hne, h]
      rw [tail, ih hs ((List.mem_cons.mp hv).resolve_left (Ne.symm h)), early_tail p s h]
      simp [pos, Nat.add_assoc]

theorem finish_early (hs : s.Perm (List.finRange n)) (p : Fin n → Nat) (v : Fin n) :
    finish p (earlyStart p s) v = completion p s v := by
  rw [completion, ← total_perm hs, prefix_eq (hs.nodup_iff.mpr (nodup_vertices n)) p v
    (hs.mem_iff.mpr (mem_vertices v))]
  rfl

theorem timed_early (hs : s.Perm (List.finRange n)) (p w : Fin n → Nat) :
    timedObjective p w (earlyStart p s) = objective p w s := by
  simp only [timedObjective, finish_early hs, objective]

theorem compress (hs : s.Perm (List.finRange n)) (ht : fits p t 0 s) (w : Fin n → Nat) :
    objective p w s ≤ timedObjective p w t := by
  rw [← timed_early hs]
  apply total_mono
  intro v hv
  have h : earlyStart p s v ≤ t v := by simpa using early_le ht v (hs.mem_iff.mpr hv)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)

theorem yes_iff_idle (g : Graph n) (p w : Fin n → Nat) (b : Nat) :
    yes g p w b ↔ yesIdle g p w b := by
  constructor
  · rintro ⟨s, hs, hb⟩
    exact ⟨s, earlyStart p s, hs, fits_early hs.1 p, by rwa [timed_early hs.1]⟩
  · rintro ⟨s, t, hs, ht, hb⟩
    exact ⟨s, hs, Nat.le_trans (compress hs.1 ht w) hb⟩

#print axioms yes_iff_idle

end Gamma.Schedule
