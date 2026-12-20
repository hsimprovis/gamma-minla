import BinaryCost

/-! A uniform polynomial bound in the length of the binary input. -/
namespace Gamma.Reduction.Binary
open Small.Direct

theorem poly_threshold : Poly thresholdCap := by
  unfold thresholdCap
  simp only [baseCap,rowCap,pairTerm,blocksCap,Small.T,targetCap,
    sumCap,chooseCap,scanCap,Small.L]
  with_reducible repeat' first
    | exact poly_vertices | apply Poly.add | apply Poly.mul | apply Poly.pow
    | exact Poly.id | exact Poly.const _

theorem poly_words : Poly wordBound := by
  unfold wordBound
  simp only [setupCap,siteCap,edgeCap,arithmeticCap,scaleCap,outputCap,
    pairsCap,blockCap,rowCap,pairTerm,blocksCap,Small.U,Small.T,targetCap,
    sumCap,chooseCap,scanCap,Small.L]
  with_reducible repeat' first
    | exact poly_ops | exact poly_vertices | exact poly_threshold
    | apply Poly.add | apply Poly.mul | apply Poly.pow
    | exact Poly.id | exact Poly.const _

/-- Space for the monitored registers, thresholds, scheduling intermediates,
input and one fresh cell per charged operation. The extra term also covers
the largest power before shifting in the schedule conversion. -/
def capacity (n : Nat) :=
  wordBound n + thresholdCap n + extraPeak (verticesCap n) +
  (n*n + 2*(n+1) + steps n)

/-- The RAM word size is a model parameter for order n. Neither the program
nor the encoder evaluates the polynomial capacity. Output is streamed. -/
def width (n : Nat) := (capacity n).log2 + 1

theorem poly_capacity : Poly capacity := by
  unfold capacity
  simp only [extraPeak]
  with_reducible repeat' first
    | exact poly_words | exact poly_threshold | exact poly_vertices | exact poly_steps
    | apply Poly.add | apply Poly.mul | apply Poly.pow
    | exact Poly.id | exact Poly.const _

theorem poly_width : Poly width :=
  (poly_capacity.add (Poly.const 1)).mono fun n =>
    Nat.succ_le_succ (Nat.log2_le_self (capacity n))

private theorem extra_le {x y : Nat} (h : x ≤ y) : extraPeak x ≤ extraPeak y := by
  unfold extraPeak
  with_reducible repeat' first
    | assumption | exact Nat.le_refl _ | apply Nat.add_le_add
    | apply Nat.mul_le_mul | apply Nat.pow_le_pow_left

private theorem parts {a b c d w : Nat} (h : a + b + c + d < 2^w) :
    a < 2^w ∧ b < 2^w ∧ c < 2^w ∧ d < 2^w := by omega

/-- Bounds for the observed construction, the converter, and addresses. -/
theorem width_ok (n k : Nat) (a : Array Bool) (hk : k ≤ n) (ha : a.size = n*n) :
    let I := Small.reduction (Runtime.cells n a) k
    let lim := 2^width n
    peak n k a < lim ∧ I.threshold < lim ∧ extraPeak I.size < lim ∧
    (source n k a).bits + (execute (source n k a)).2 < lim := by
  have hh : capacity n < 2^width n := Nat.lt_log2_self
  unfold capacity at hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parts hh
  have ht : (execute (source n k a)).2 ≤ steps n := by
    rw [execute_source n k a hk]
    exact steps_bound n k a
  exact ⟨Nat.lt_of_le_of_lt (reduction_words n k a hk ha) h₁,
    Nat.lt_of_le_of_lt (threshold_value _ _) h₂,
    Nat.lt_of_le_of_lt (extra_le (Small.polynomial_bound _ _)) h₃,
    Nat.lt_of_le_of_lt (Nat.add_le_add (source_size n k a ha).2 ht) h₄⟩

def emitBits (w : Nat) (x : Input) := pack w (execute x).1

private theorem fits_schedule (I : Instance) {w : Nat} (h : extraPeak I.size < 2^w) :
    I.size < 2^w ∧ 2*I.size ≤ 2^w ∧ Schedule.bound I < 2^w := by
  unfold extraPeak at h
  rw [Schedule.bound, Schedule.offset_formula]
  omega

theorem output_exact (n k : Nat) (a : Array Bool) (hk : k ≤ n) (ha : a.size = n*n) :
    unpack (emitBits (width n) (source n k a)) = expected (Small.reduction (Runtime.cells n a) k) := by
  have hw := width_ok n k a hk ha
  obtain ⟨hs,hv,hb⟩ := fits_schedule _ hw.2.2.1
  rw [emitBits,execute_source n k a hk,run_spec]
  exact unpack_expected _ _ (Small.reduction_family _ _).1 hs hv hw.2.1 hb

/-- The constants are chosen before the graph, the target and the input length. -/
theorem polynomial_time :
    ∃ c d : Nat, ∀ (n k : Nat) (a : Array Bool), k ≤ n → a.size = n*n →
      bitTime (width n) (source n k a) ≤ c * ((source n k a).bits + 1)^d := by
  obtain ⟨c,d,h⟩ := (poly_budget poly_width).input
  exact ⟨c,d, fun n k a hk ha => Nat.le_trans (bitTime_le n k _ a hk ha)
    (h n _ (source_size n k a ha).1)⟩

#print axioms output_exact
#print axioms polynomial_time

end Gamma.Reduction.Binary
