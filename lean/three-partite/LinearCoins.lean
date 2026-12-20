import DimBase

/-!
# Pairwise independent coins with a linear number of seeds

Rows are seeds, and columns are indexed from zero. Column i computes the
parity of the seed bits selected by the nonzero binary label i + 1.
The sum identities below work for arbitrary natural-valued test functions,
so that no probability library or division of hit counts is needed.
-/
namespace Gamma.Dim.LinearCoins

abbrev Row := Nat → Bool

/-- Adjoin a low seed bit. The first column reads just this bit. The
remaining columns come in pairs with the same high part of the label. -/
private def extend (b : Bool) (r : Row) : Row
  | 0 => b
  | i+1 => if b && i % 2 == 1 then !(r (i/2)) else r (i/2)

def rows : Nat → List Row
  | 0 => [fun _ => false]
  | d+1 => (rows d).map (extend false) ++ (rows d).map (extend true)

theorem length (d : Nat) : (rows d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [rows, ih, Nat.pow_succ, Nat.mul_two]

def total (d : Nat) (f : Row → Nat) : Nat := ((rows d).map f).sum

private theorem step (d : Nat) (f : Row → Nat) :
    total (d+1) f =
    total d (fun r => f (extend false r)) + total d (fun r => f (extend true r)) := by
  simp [total, rows, Function.comp_def]

private theorem const (d a : Nat) : total d (fun _ => a) = 2^d * a := by
  induction d with
  | zero => simp [total, rows]
  | succ d ih => rw [step, ih, Nat.pow_succ, Nat.mul_two, Nat.add_mul]

theorem single (d i : Nat) (hi : i + 1 < 2^d) (f : Bool → Nat) :
    2 * total d (fun r => f (r i)) = 2^d * (f false + f true) := by
  induction d generalizing i f with
  | zero => simp at hi
  | succ d ih =>
    rw [step, Nat.mul_add, Nat.pow_succ]
    rw [Nat.pow_succ] at hi
    cases i with
    | zero =>
      simp only [extend, const, Nat.mul_add, Nat.mul_two, Nat.add_mul]
      omega
    | succ i =>
      have h := ih (i/2) (by omega)
      simp only [extend, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        if_false, beq_iff_eq]
      by_cases he : i % 2 = 1
      · rw [h f]
        simp only [he, if_true]
        rw [h (fun b => f (!b))]
        simp only [Bool.not_true, Bool.not_false, Nat.mul_add, Nat.mul_two, Nat.add_mul]
        omega
      · simp only [if_neg he, h f, Nat.mul_add, Nat.mul_two, Nat.add_mul]
        omega

/-- Distinct columns attain each of the four Boolean pairs equally often.
For two columns with the same high label, their low bits must differ. -/
theorem pair (d i j : Nat) (hi : i + 1 < 2^d) (hj : j + 1 < 2^d) (hne : i ≠ j)
    (f : Bool → Bool → Nat) :
    4 * total d (fun r => f (r i) (r j)) =
    2^d * (f false false + f true false + f false true + f true true) := by
  induction d generalizing i j f with
  | zero => simp at hi
  | succ d ih =>
    rw [Nat.pow_succ] at hi hj
    rw [step, Nat.mul_add, Nat.pow_succ]
    simp only [Nat.mul_two, Nat.add_mul, Nat.mul_add]
    cases i <;> cases j
    case zero.zero => contradiction
    case zero.succ j =>
      have h := single d (j/2) (by omega)
      have h₁ := h (f false)
      have h₂ := h (f true)
      have h₃ := h (fun b => f true (!b))
      by_cases he : j % 2 = 1 <;>
        simp [extend, he, Nat.mul_add] at h₁ h₂ h₃ ⊢ <;> omega
    case succ.zero i =>
      have h := single d (i/2) (by omega)
      have h₁ := h (fun b => f b false)
      have h₂ := h (fun b => f b true)
      have h₃ := h (fun b => f (!b) true)
      by_cases he : i % 2 = 1 <;>
        simp [extend, he, Nat.mul_add] at h₁ h₂ h₃ ⊢ <;> omega
    case succ.succ i j =>
      by_cases he : i/2 = j/2
      · have h := single d (j/2) (by omega)
        have h₁ := h (fun b => f b b)
        have h₂ := h (fun b => f b (!b))
        have h₃ := h (fun b => f (!b) b)
        rcases show (i % 2 = 0 ∧ j % 2 = 1) ∨ (i % 2 = 1 ∧ j % 2 = 0)
            from by omega with ⟨ei, ej⟩ | ⟨ei, ej⟩ <;>
          simp [extend, he, ei, ej, Nat.mul_add] at h₁ h₂ h₃ ⊢ <;> omega
      · have h := ih (i/2) (j/2) (by omega) (by omega) he
        have h₁ := h f
        have h₂ := h (fun b c => f (if i % 2 = 1 then !b else b)
          (if j % 2 = 1 then !c else c))
        by_cases ei : i % 2 = 1 <;> by_cases ej : j % 2 = 1 <;>
          simp [extend, ei, ej, Nat.mul_add] at h₁ h₂ ⊢ <;> omega

end Gamma.Dim.LinearCoins
