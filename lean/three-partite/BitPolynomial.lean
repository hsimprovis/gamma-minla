import Std

/-! Polynomial majorants for natural-valued costs. Coefficients and degrees
are independent of input size. The shift by one also covers empty inputs.

After unfolding the cost functions, prove large polynomial expressions with

```
with_reducible repeat' first
  | apply Poly.add | apply Poly.mul | apply Poly.pow
  | exact Poly.id | exact Poly.const _
```

Restricted unfolding avoids evaluating powers when matching operations. -/
namespace Gamma.Reduction.Binary

def Poly (f : Nat → Nat) : Prop := ∃ c d : Nat, ∀ n, f n ≤ c * (n + 1)^d

namespace Poly
variable {f g : Nat → Nat}

theorem const (c : Nat) : Poly (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

theorem id : Poly (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨a, i, ha⟩ := hf
  obtain ⟨b, j, hb⟩ := hg
  refine ⟨a + b, max i j, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans (ha n) (Nat.mul_le_mul_left a
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left i j))))
    (Nat.le_trans (hb n) (Nat.mul_le_mul_left b
      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right i j))))

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨a, i, ha⟩ := hf
  obtain ⟨b, j, hb⟩ := hg
  refine ⟨a * b, i + j, fun n => ?_⟩
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (ha n) (hb n)

theorem pow (hf : Poly f) (k : Nat) : Poly (fun n => (f n)^k) := by
  obtain ⟨a, i, ha⟩ := hf
  refine ⟨a^k, i * k, fun n => ?_⟩
  rw [Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (ha n) k

theorem mono (hf : Poly f) (h : ∀ n, g n ≤ f n) : Poly g := by
  obtain ⟨a, i, ha⟩ := hf
  exact ⟨a, i, fun n => Nat.le_trans (h n) (ha n)⟩

/-- The bound transfers to any larger input measure without assuming f is monotone. -/
theorem input (hf : Poly f) : ∃ c d : Nat, ∀ n m, n ≤ m → f n ≤ c * (m + 1)^d := by
  obtain ⟨a, i, ha⟩ := hf
  exact ⟨a, i, fun n m h => Nat.le_trans (ha n)
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.succ_le_succ h) i))⟩

end Poly
end Gamma.Reduction.Binary
