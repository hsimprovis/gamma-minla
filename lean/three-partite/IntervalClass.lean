import Intervals

/-! The full arc relation is represented, including every transitive arc. -/
namespace Gamma
variable {n : Nat}

private theorem compareCounts {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x, p x → q x) :
    (l.filter p).length ≤ (l.filter q).length ∧
    (∀ x ∈ l, q x → ¬ p x → (l.filter p).length < (l.filter q).length) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x
    simp only [List.filter_cons, List.mem_cons]
    constructor
    · split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | contradiction | grind
    · intro y hy hyq hyp
      rcases hy with rfl | hy
      · rw [if_neg hyp, if_pos hyq, List.length_cons]
        omega
      · have := ih.2 y hy hyq hyp
        split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | grind

/-- Left endpoints count predecessors. Right endpoints count vertices
with strictly larger successor sets, with multiplicity. -/
theorem gamma_iff_interval (g : Graph n) : IsGamma g ↔ Dim.Interval g := by
  constructor
  · intro hg
    let larger := fun u x => decide (¬ SubsetOut g x u)
    let r := fun u => ((List.finRange n).filter (larger u)).length
    have sep (u v : Fin n) : Arc g u v ↔ r u < indegree g v := by
      constructor
      · intro edge
        have h (x : Fin n) (hx : larger u x) : g x v := by
          have hn : ¬ SubsetOut g x u := of_decide_eq_true hx
          exact ((hg.2 x u).resolve_left hn) v edge
        exact (compareCounts (larger u) (fun x => g x v) (List.finRange n) h).2
          u (mem_vertices u) edge (by simp [larger, SubsetOut])
      · intro lt
        by_cases edge : Arc g u v
        · exact edge
        · have h (x : Fin n) (hx : g x v) : larger u x :=
            decide_eq_true (fun sub : SubsetOut g x u => edge (sub v hx))
          exact False.elim (Nat.not_le_of_lt lt
            (compareCounts (fun x => g x v) (larger u) (List.finRange n) h).1)
    refine ⟨fun i => indegree g i, fun i => r i, ?_, ?_⟩
    · intro i
      have := mt (sep i i).mpr (hg.1 i)
      dsimp only
      omega
    · intro i j
      dsimp only
      rw [sep]
      omega
  · rintro ⟨l,r,valid,arc⟩
    constructor
    · intro i e
      exact (Int.not_lt_of_ge (valid i)) ((arc i i).mp e)
    · intro i j
      rcases Int.le_total (r i) (r j) with h | h
      · exact .inr fun v e => (arc i v).mpr (Int.lt_of_le_of_lt h ((arc j v).mp e))
      · exact .inl fun v e => (arc j v).mpr (Int.lt_of_le_of_lt h ((arc i v).mp e))

/-- Inversion graph of 2143, using zero-based indices. Even allowing
both directions on an edge cannot give a nested successor family. -/
def swapPairs (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
def isInversionPair (i j : Fin 4) : Prop :=
  (i < j ∧ swapPairs j < swapPairs i) ∨ (j < i ∧ swapPairs i < swapPairs j)

theorem permutation_2143 :
    (∀ i, swapPairs (swapPairs i) = i) ∧
    ∀ g : Graph 4, (∀ i j, (Arc g i j ∨ Arc g j i) ↔ isInversionPair i j) → ¬ IsGamma g := by
  refine ⟨by decide, ?_⟩
  intro g h hg
  have e := (h 0 1).mpr (by unfold isInversionPair; decide)
  have f := (h 2 3).mpr (by unfold isInversionPair; decide)
  have no (u v : Fin 4) (hv : ¬ isInversionPair u v) : ¬ Arc g u v :=
    fun a => hv ((h u v).mp (.inl a))
  rcases e with e | e <;> rcases f with f | f
  · rcases hg.2 0 2 with a | a
    · exact no 2 1 (by unfold isInversionPair; decide) (a 1 e)
    · exact no 0 3 (by unfold isInversionPair; decide) (a 3 f)
  · rcases hg.2 0 3 with a | a
    · exact no 3 1 (by unfold isInversionPair; decide) (a 1 e)
    · exact no 0 2 (by unfold isInversionPair; decide) (a 2 f)
  · rcases hg.2 1 2 with a | a
    · exact no 2 0 (by unfold isInversionPair; decide) (a 0 e)
    · exact no 1 3 (by unfold isInversionPair; decide) (a 3 f)
  · rcases hg.2 1 3 with a | a
    · exact no 3 0 (by unfold isInversionPair; decide) (a 0 e)
    · exact no 1 2 (by unfold isInversionPair; decide) (a 2 f)

end Gamma
