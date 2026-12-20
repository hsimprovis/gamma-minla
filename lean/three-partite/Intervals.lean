import DimBase
import LayoutSetup
import PointPacking

/-! Closed integer intervals for the prefix construction and its order dual. -/

namespace Gamma.Dim
open Reduction
variable {n : Nat}

def Interval (g : Graph n) : Prop :=
  ∃ l r : Fin n → Int, (∀ i, l i ≤ r i) ∧ (∀ i j, Arc g i j ↔ r i < l j)

/-- Reflect the intervals across zero. -/
theorem interval_dual {g : Graph n} (h : Interval g) : Interval (dual g) := by
  obtain ⟨l, r, hlr, ha⟩ := h
  refine ⟨fun i => -r i, fun i => -l i, fun i => Int.neg_le_neg (hlr i), ?_⟩
  intro i j
  change Arc g j i ↔ -l i < -r j
  rw [ha]
  omega

private def weight : Vertex → Nat
  | .source i | .sink i => i
  | .middle q j => q + j

private theorem bound (v : Fin n → Vertex) (s : List (Fin n)) (i : Fin n) (hi : i ∈ s) :
    weight (v i) ≤ (s.map (fun k => weight (v k))).sum := by
  induction s with
  | nil => simp at hi
  | cons k s ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · have := ih h
      omega

/- Sources share the leftmost endpoint and sinks share the rightmost.
Each middle spans the central point B + 1. -/
private def leftEnd (B : Int) : Vertex → Int
  | .source _ => 0
  | .middle q _ => q + 1
  | .sink i => 2 * B + 2 - i

private def rightEnd (B : Int) : Vertex → Int
  | .source i => i
  | .middle _ j => 2 * B + 1 - j
  | .sink _ => 2 * B + 2

theorem interval_vertices (v : Fin n → Vertex) : Interval (fromVertices v) := by
  let B := ((List.finRange n).map (fun k => weight (v k))).sum
  have hb (i : Fin n) : weight (v i) ≤ B := bound v _ i (mem_vertices i)
  refine ⟨fun i => leftEnd B (v i), fun i => rightEnd B (v i), ?_, ?_⟩
  · intro i
    have hi := hb i
    change leftEnd B (v i) ≤ rightEnd B (v i)
    generalize v i = x at hi ⊢
    cases x <;> simp only [weight, leftEnd, rightEnd] at hi ⊢ <;> omega
  · intro i j
    have hi := hb i
    have hj := hb j
    change joins (v i) (v j) = true ↔ rightEnd B (v i) < leftEnd B (v j)
    generalize v i = x at hi ⊢
    generalize v j = y at hj ⊢
    cases x <;> cases y <;> simp [weight, joins, leftEnd, rightEnd] at hi hj ⊢ <;> omega

theorem interval (I : Instance) : Interval I.graph ∧ Interval (dual I.graph) :=
  ⟨interval_vertices I.vertex, interval_dual (interval_vertices I.vertex)⟩

def CompleteEnds (g : Graph n) : Prop :=
  ∀ s t, Source g s → Sink g t → Arc g s t

open Reduction.Layout

/-- Positive prefix lengths rule out any extra sources or sinks among the middles. -/
theorem good_ends {I : Instance} (ha : 0 < I.A) (hg : Good I) :
    CompleteEnds I.graph := by
  have pos (i : MiddleIndex I) : 0 < (pt I i).q ∧ 0 < (pt I i).j := by
    rcases hg i with h | h
    · rw [h]
      exact ⟨ha, ha⟩
    · exact ⟨h.1, h.2.2.1⟩
  let z : Fin I.A := ⟨0, ha⟩
  intro s t hs ht
  have srcLabel : ∃ a, I.vertex s = .source a := by
    have h := hs (src I z)
    rw [← id_tag I s] at h ⊢
    generalize tag I s = a at h ⊢
    cases a with
    | src i => exact ⟨_, vertex_src I i⟩
    | snk i => exact False.elim (h (by simp [Arc, Instance.graph, fromVertices, idOf, joins]))
    | mid i =>
      apply False.elim
      apply h
      simp [Arc, Instance.graph, fromVertices, idOf, joins, z]
      exact (pos i).1
  have snkLabel : ∃ b, I.vertex t = .sink b := by
    have h := ht (snk I z)
    rw [← id_tag I t] at h ⊢
    generalize tag I t = b at h ⊢
    cases b with
    | snk i => exact ⟨_, vertex_snk I i⟩
    | src i => exact False.elim (h (by simp [Arc, Instance.graph, fromVertices, idOf, joins]))
    | mid i =>
      apply False.elim
      apply h
      simp [Arc, Instance.graph, fromVertices, idOf, joins, z]
      exact (pos i).2
  obtain ⟨a, h₁⟩ := srcLabel
  obtain ⟨b, h₂⟩ := snkLabel
  simp [Arc, Instance.graph, fromVertices, h₁, h₂, joins]

theorem completeEnds (g : Graph n) (k : Nat) :
    CompleteEnds (reduction g k).graph ∧ CompleteEnds (dual (reduction g k).graph) := by
  have h : CompleteEnds (reduction g k).graph := by
    rw [factorization]
    exact good_ends (Nat.zero_lt_succ _) (good_of_classified (classified_transfer (ordinary_points g)))
  exact ⟨h, fun s t hs ht => h t s ht hs⟩

end Gamma.Dim
