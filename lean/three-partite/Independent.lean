import Gamma

/-!
# Weighted penalties for adjacent pairs

Each subset is represented by a list without repetitions. An edge is
written once with an arbitrary orientation. For positive integral edge
weights, the best score |S| minus twice the internal edge weight is the
independence number. The threshold theorem below needs neither simplicity
nor an ordering of the edges.
-/

namespace Gamma.IS

structure Edge (n : Nat) where
  u : Fin n
  v : Fin n
  w : Nat

variable {n : Nat}

abbrev Internal (e : Edge n) (s : List (Fin n)) : Prop := e.u ∈ s ∧ e.v ∈ s

abbrev Independent (edges : List (Edge n)) (s : List (Fin n)) : Prop :=
  ∀ e ∈ edges, ¬ Internal e s

def penalty (edges : List (Edge n)) (s : List (Fin n)) : Nat :=
  (edges.map fun e => if Internal e s then e.w else 0).sum

def score (edges : List (Edge n)) (s : List (Fin n)) : Int :=
  (s.length : Int) - 2 * (penalty edges s : Int)

def HasIS (edges : List (Edge n)) (k : Nat) : Prop :=
  ∃ s, s.Nodup ∧ Independent edges s ∧ k ≤ s.length

theorem penalty_zero {edges : List (Edge n)} {s : List (Fin n)}
    (h : Independent edges s) : penalty edges s = 0 := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons.mpr (.inr hx)))
    simpa only [penalty, List.map_cons, List.sum_cons, if_neg he, Nat.zero_add] using ht

private theorem remove_once (s : List (Fin n)) (hd : s.Nodup) (v : Fin n) :
    v ∉ s.erase v := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hd
    by_cases he : x = v
    · subst x
      simpa using hx
    · simp [he, Ne.symm he, ih ht]

/-- Resolve internal edges one at a time by deleting at most one endpoint
per edge that was internal to the original subset. -/
theorem prune (edges : List (Edge n)) (s : List (Fin n))
    (hw : ∀ e ∈ edges, 1 ≤ e.w) (hd : s.Nodup) :
    ∃ t, t.Sublist s ∧ Independent edges t ∧ s.length ≤ t.length + penalty edges s := by
  induction edges with
  | nil => exact ⟨s, .refl _, by simp [Independent], by simp [penalty]⟩
  | cons e es ih =>
    obtain ⟨t, ht, hi, hl⟩ := ih (fun x hx => hw x (List.mem_cons.mpr (.inr hx)))
    have he := hw e (by simp)
    have hp : penalty (e :: es) s = (if Internal e s then e.w else 0) + penalty es s := by
      simp only [penalty, List.map_cons, List.sum_cons]
    by_cases hr : Internal e t
    · have hre : Internal e s := ⟨ht.subset hr.1, ht.subset hr.2⟩
      refine ⟨t.erase e.u, List.erase_sublist.trans ht, ?_, ?_⟩
      · intro f hf hu
        rcases List.mem_cons.mp hf with heq | hf
        · subst f
          exact remove_once t (ht.nodup hd) e.u hu.1
        · exact hi f hf ⟨List.erase_subset hu.1, List.erase_subset hu.2⟩
      · rw [hp, if_pos hre, List.length_erase_of_mem hr.1]
        omega
    · refine ⟨t, ht, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with heq | hf
        · subst f
          exact hr
        · exact hi f hf
      · rw [hp]
        omega

theorem quadratic_threshold (edges : List (Edge n)) (hw : ∀ e ∈ edges, 1 ≤ e.w)
    (k : Nat) :
    HasIS edges k ↔ ∃ s, s.Nodup ∧ k + 2 * penalty edges s ≤ s.length := by
  constructor
  · rintro ⟨s, hd, hi, hk⟩
    exact ⟨s, hd, by simpa [penalty_zero hi] using hk⟩
  · rintro ⟨s, hd, hk⟩
    obtain ⟨t, ht, hi, hl⟩ := prune edges s hw hd
    exact ⟨t, ht.nodup hd, hi, by omega⟩

theorem score_threshold (edges : List (Edge n)) (hw : ∀ e ∈ edges, 1 ≤ e.w) (k : Nat) :
    HasIS edges k ↔ ∃ s, s.Nodup ∧ (k : Int) ≤ score edges s := by
  rw [quadratic_threshold edges hw]
  unfold score
  constructor <;> rintro ⟨s, hd, h⟩ <;> exact ⟨s, hd, by omega⟩

/-- Gap argument with independent upper and lower constructions. The
lower construction may select a different subset for each candidate.
The strict lower inequality excludes a tie at the half-unit threshold. -/
theorem robust_threshold {α : Type} (ok : α → Prop) (value : α → Int)
    (edges : List (Edge n)) (hw : ∀ e ∈ edges, 1 ≤ e.w) (B scale err : Int)
    (hs : 0 ≤ scale) (hg : 2 * err ≤ scale)
    (upper : ∀ s : List (Fin n), s.Nodup → ∃ t, ok t ∧
      value t ≤ B - scale * score edges s + err)
    (lower : ∀ t, ok t → ∃ s : List (Fin n), s.Nodup ∧
      B - scale * score edges s - err < value t)
    (k : Nat) :
    HasIS edges k ↔ ∃ t, ok t ∧ value t ≤ B - scale * (k : Int) + err := by
  rw [score_threshold edges hw]
  constructor
  · rintro ⟨s, hd, hk⟩
    obtain ⟨t, ht, hc⟩ := upper s hd
    have hmul := Int.mul_le_mul_of_nonneg_left hk hs
    exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, hc⟩
    obtain ⟨s, hd, hv⟩ := lower t ht
    refine ⟨s, hd, ?_⟩
    by_cases h : (k : Int) ≤ score edges s
    · exact h
    · have hlt : score edges s + 1 ≤ (k : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hlt hs
      rw [Int.mul_add, Int.mul_one] at hmul
      omega

end Gamma.IS
