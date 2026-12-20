import DimBase
import Complete
import CountingActual

/-!
# Two single-machine scheduling objectives

A schedule is a feasible permutation run without idle time. A job's completion
time includes its own processing time. Reversing the precedence graph and
permutation interchanges the processing times and weights. All degree counts
are taken in the input adjacency matrix, including transitive arcs.
-/

namespace Gamma.Schedule
open Transfer Transfer.Counting
open Reduction.Layout (idx_get cost_matrix matrix)
open Reduction (independentYes reduction decisionYes)

variable {n : Nat} {g : Graph n} {s : Order n}

def completion (p : Fin n → Nat) (s : Order n) (v : Fin n) : Nat :=
  total (fun u => if pos s u ≤ pos s v then p u else 0) (List.finRange n)

def objective (p w : Fin n → Nat) (s : Order n) : Nat :=
  total (fun v => w v * completion p s v) (List.finRange n)

def yes (g : Graph n) (p w : Fin n → Nat) (b : Nat) : Prop :=
  ∃ s, Feasible g s ∧ objective p w s ≤ b

def ones (_ : Fin n) : Nat := 1

def load (g : Graph n) (v : Fin n) : Nat :=
  n + indegree g v - outdegree g v

def offset (n : Nat) : Nat := n * sumN n (fun i => i + 1)

theorem offset_formula (n : Nat) : offset n = n^2 * (n+1) / 2 := by
  have h : 2 * sumN n (fun i => i+1) = n * (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sumN_succ, Nat.mul_add, ih, Nat.succ_mul n (n+1+1), Nat.mul_succ n (n+1)]
      omega
  have e : 2 * offset n = n^2 * (n+1) := by
    rw [offset, Nat.mul_left_comm, h, ← Nat.mul_assoc, Nat.pow_two]
  omega

theorem load_bounds (h : ∀ v, ¬ Arc g v v) (v : Fin n) :
    1 ≤ load g v ∧ load g v ≤ 2*n - 1 := by
  have strict (f : Fin n → Bool) (hf : ¬ f v) :
      ((List.finRange n).filter f).length < n := by
    have lt : ((List.finRange n).filter f).length < (List.finRange n).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨v, mem_vertices v, hf⟩
    simpa using lt
  have hin : indegree g v < n := strict (fun u => g u v) (h v)
  have hout : outdegree g v < n := strict (g v) (h v)
  unfold load
  omega

theorem pos_reverse (hs : s.Perm (List.finRange n)) (v : Fin n) :
    pos s.reverse v + pos s v + 1 = n := by
  have len : s.length = n := by simpa using hs.length_eq
  have nd := hs.nodup_iff.mpr (nodup_vertices n)
  have nd' := (List.reverse_perm s).nodup_iff.mpr nd
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (hs.mem_iff.mpr (mem_vertices v))
  have hr : s.length - 1 - i < s.reverse.length := by rw [List.length_reverse]; omega
  have eq := idx_get s.reverse nd' _ hr
  simp only [List.getElem_reverse, show s.length - 1 - (s.length - 1 - i) = i by omega] at eq
  rw [eq, idx_get s nd]
  omega

theorem feasible_reverse (hs : Feasible g s) : Feasible (Dim.dual g) s.reverse := by
  refine ⟨(List.reverse_perm s).trans hs.1, ?_⟩
  intro u v huv
  have := hs.2 v u huv
  have := pos_reverse hs.1 u
  have := pos_reverse hs.1 v
  omega

theorem objective_reverse (hs : s.Perm (List.finRange n)) (p w : Fin n → Nat) :
    objective w p s.reverse = objective p w s := by
  simp only [objective, completion, ← total_mul]
  rw [total_swap (fun v u => p v * (if pos s.reverse u ≤ pos s.reverse v then w u else 0))]
  apply total_congr
  intro u _
  apply total_congr
  intro v _
  have e : pos s.reverse u ≤ pos s.reverse v ↔ pos s v ≤ pos s u := by
    have := pos_reverse hs u
    have := pos_reverse hs v
    omega
  simp only [e]
  split <;> simp [Nat.mul_comm]

theorem yes_reverse (g : Graph n) (p w : Fin n → Nat) (b : Nat) :
    yes g p w b ↔ yes (Dim.dual g) w p b := by
  constructor <;> rintro ⟨s, hs, hb⟩
  · exact ⟨_, feasible_reverse hs, by rwa [objective_reverse hs.1]⟩
  · exact ⟨_, feasible_reverse hs, by rwa [objective_reverse hs.1]⟩

private theorem rank_sum (hs : s.Perm (List.finRange n)) (f : Nat → Nat) :
    total (fun v => f (pos s v)) (List.finRange n) = sumN n f := by
  have ranks : s.map (pos s) = List.range n := by
    apply List.ext_getElem
    · simpa using hs.length_eq
    · intro i hi _
      simp only [List.getElem_map, List.getElem_range]
      exact idx_get s (hs.nodup_iff.mpr (nodup_vertices _)) _ _
  rw [← total_perm hs, ← total_map f (pos s), ranks]
  rfl

theorem completion_ones (hs : s.Perm (List.finRange n)) (v : Fin n) :
    completion ones s v = pos s v + 1 := by
  have h := pos_reverse hs v
  unfold completion ones
  rw [rank_sum hs (fun i => if i ≤ pos s v then 1 else 0), sumN_count]
  have eq (k : Nat) : count (fun i => i ≤ pos s v) k = min (pos s v + 1) k := by
    induction k with
    | zero => simp [count]
    | succ k ih =>
      rw [count, ih]
      split <;> omega
  rw [eq, Nat.min_eq_left (by omega)]

private theorem filter_charge (l : List α) (f : α → Bool) (c : Nat) :
    (l.filter f).length * c = total (fun x => if f x then c else 0) l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    cases h : f a <;> simp [h, total, Nat.add_mul, ih, Nat.add_comm]

/-- Every incoming arc charges the rank of its head. This is the rank
charged at its tail plus its length. Feasibility prevents truncation. -/
private theorem arc_identity (hs : Feasible g s) :
    total (fun v => indegree g v * (pos s v + 1)) (List.finRange n) =
    cost g s + total (fun v => outdegree g v * (pos s v + 1)) (List.finRange n) := by
  simp only [indegree, outdegree, filter_charge, cost_matrix]
  rw [total_swap (fun v u => if g u v then pos s v + 1 else 0), ← total_add]
  apply total_congr
  intro u _
  rw [← total_add]
  apply total_congr
  intro v _
  unfold matrix
  cases h : g u v
  · simp
  · have := hs.2 u v h
    simp
    omega

theorem weighted_identity (hs : Feasible g s) :
    objective ones (load g) s = cost g s + offset n := by
  simp only [objective, completion_ones hs.1]
  apply Nat.add_right_cancel (m := total (fun v => outdegree g v * (pos s v + 1)) (List.finRange n))
  have weights (v : Fin n) :
      load g v * (pos s v + 1) + outdegree g v * (pos s v + 1) =
      n * (pos s v + 1) + indegree g v * (pos s v + 1) := by
    have hout : outdegree g v ≤ n := by simpa [outdegree] using List.length_filter_le (g v) (List.finRange n)
    rw [← Nat.add_mul, load, Nat.sub_add_cancel (by omega), Nat.add_mul]
  rw [← total_add]
  simp only [weights]
  rw [total_add, total_mul, rank_sum hs.1 (fun i => i + 1), arc_identity hs, offset]
  omega

theorem unweighted_identity (hs : Feasible g s) :
    objective (load g) ones s.reverse = cost g s + offset n := by
  rw [objective_reverse hs.1, weighted_identity hs]

theorem weighted_iff (g : Graph n) (b : Nat) :
    (∃ s, Feasible g s ∧ cost g s ≤ b) ↔ yes g ones (load g) (b + offset n) := by
  constructor <;> rintro ⟨s, hs, hb⟩ <;> refine ⟨s, hs, ?_⟩
  · rw [weighted_identity hs]
    omega
  · rw [weighted_identity hs] at hb
    omega

theorem unweighted_iff (g : Graph n) (b : Nat) :
    (∃ s, Feasible g s ∧ cost g s ≤ b) ↔
    yes (Dim.dual g) (load g) ones (b + offset n) :=
  (weighted_iff g b).trans (yes_reverse _ _ _ _)

/-- Independent Set to weighted completion time with unit processing times. -/
theorem weighted_correct (g : Graph n) (k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    independentYes g k ↔ yes (reduction g k).graph ones (load (reduction g k).graph)
      ((reduction g k).threshold + offset (reduction g k).size) :=
  (Reduction.correct n k g hn hk).trans (weighted_iff _ _)

/-- Independent Set to total completion time with equal weights. -/
theorem unweighted_correct (g : Graph n) (k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    independentYes g k ↔ yes (Dim.dual (reduction g k).graph) (load (reduction g k).graph) ones
      ((reduction g k).threshold + offset (reduction g k).size) :=
  (Reduction.correct n k g hn hk).trans (unweighted_iff _ _)

#print axioms weighted_correct
#print axioms unweighted_correct
#print axioms load_bounds
#print axioms offset_formula

end Gamma.Schedule
