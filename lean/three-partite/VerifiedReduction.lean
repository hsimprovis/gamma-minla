import BinaryBound
import RealSchedules
import LinearUpper

/-! One statement for the decoded output, time and mathematical decisions.
All the data in the output are determined by the same order and its dual. -/
namespace Gamma.Reduction.Binary
open Small.Direct Schedule

theorem logarithmic_width :
    ∃ a b : Nat, ∀ n, width n ≤ a + ((n+1).log2 + 1) * b := by
  obtain ⟨c,d,h⟩ := poly_capacity
  refine ⟨c.log2+1,d,fun n => ?_⟩
  unfold width
  by_cases hz : capacity n = 0
  · rw [hz]
    change 1 ≤ _
    omega
  apply (Nat.log2_lt hz).mpr
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (h n) (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (Nat.succ_pos n)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)))

/-- Conditions on the register and address widths used for this run.
The arithmetic routines take full-width operands and retain the full result. -/
structure FitsRun (n k : Nat) (a : Array Bool) : Prop where
  construction : peak n k a < 2^width n
  conversion : extraPeak (Small.reduction (Runtime.cells n a) k).size < 2^width n
  addresses : (source n k a).bits + (execute (source n k a)).2 < 2^width n
  operations : ∀ x y, x < 2^width n → y < 2^width n →
    let u := encode (width n) x
    let v := encode (width n) y
    decode (add u v false).1 = x+y ∧ (add u v false).2 ≤ tariff (width n) ∧
    decode (mul u v).1 = x*y ∧ (mul u v).2 ≤ tariff (width n)

theorem fits_run (n k : Nat) (a : Array Bool) (hk : k ≤ n) (ha : a.size = n*n) :
    FitsRun n k a := by
  obtain ⟨hc,_,hs,ha'⟩ := width_ok n k a hk ha
  exact ⟨hc,hs,ha',arithmetic (width n)⟩

/-- Every valid Independent Set instance is represented by its dense Boolean
matrix and target. The polynomial constants are uniform over all such inputs.
The fractional realizers are properties of the orders, not packet fields. -/
theorem verified_reduction :
    ∃ c d : Nat, ∀ (n k : Nat) (a : Array Bool), 0 < n → k ≤ n → a.size = n*n →
    let x := source n k a
    let g := Runtime.cells n a
    let I := Small.reduction g k
    let h := I.graph
    let v := load h
    let b := bound I
    bitTime (width n) x ≤ c * (x.bits + 1)^d ∧
    FitsRun n k a ∧
    unpack (emitBits (width n) x) = expected I ∧
    I.size ≤ Small.cSize * (n+3)^26 ∧ IsGamma h ∧
    Restricted h ∧ Restricted (Dim.dual h) ∧
    Dim.LinearUpper h ∧ Dim.LinearUpper (Dim.dual h) ∧
    (∀ i, 1 ≤ v i ∧ v i ≤ 2 * I.size - 1) ∧
    b ≤ 2 * I.size^3 ∧
    (independentYes g k ↔ decisionYes I) ∧
    (independentYes g k ↔ yesReal h ones v b) ∧
    (independentYes g k ↔ yesReal (Dim.dual h) v ones b) := by
  obtain ⟨c,d,ht⟩ := polynomial_time
  refine ⟨c,d,fun n k a hn hk ha => ?_⟩
  let g := Runtime.cells n a
  obtain ⟨sz, fwd, rev, hv, hb, w, u⟩ := Small.both_real g k hn hk
  obtain ⟨lf,lr⟩ := Dim.linearUpper (Small.reduction g k).vertex
  exact ⟨ht n k a hk ha, fits_run n k a hk ha, output_exact n k a hk ha,
    sz, (Small.reduction_family g k).1, fwd, rev, lf, lr, hv, hb,
    Small.correct g k hn hk, w, u⟩

#print axioms verified_reduction

end Gamma.Reduction.Binary
