import Std

/-! # Numerical margins for the polynomial parameter choice -/

namespace Gamma.Margins

/-- The two errors are bounded using the common factors s³L¹² and s³L⁹,
respectively. All variables, including the upper bounds, are natural numbers. -/
theorem margins {n s L M T U a P m e : Nat}
    (hs : s = n + 3) (hL : L = 1000 * s^3) (hM : M = L^7) (hT : T = L^2)
    (hU : U ≤ s * L) (ha : a ≤ s * L) (hP : P ≤ L^4)
    (hm : m ≤ 7 * n * M) (he : e ≤ n^2) :
    6*n*M*U*P + U*P^2 < 2*M^2 ∧
    4*(60*M*n*e*T + U*P^2 + 5*m*a^2) < M*T*L := by
  have hn : n ≤ s := by omega
  have sp : 0 < s := by omega
  have sp3 : 0 < s^3 := Nat.pow_pos sp
  have lp : 0 < L := by omega
  have ss : s ≤ s^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right sp (show 1 ≤ 3 by decide)
  have ss2 : s^2 ≤ s^3 := Nat.pow_le_pow_right sp (by decide)
  have small : U*P^2 ≤ s^3 * L^9 := by
    calc
      _ ≤ (s*L)*(L^4)^2 := Nat.mul_le_mul hU (Nat.pow_le_pow_left hP 2)
      _ = s * L^9 := by rw [← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm L]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ss
  constructor
  · have big : 6*n*M*U*P ≤ 6*(s^3 * L^12) := by
      calc
        _ ≤ 6*s*M*(s*L)*L^4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right M
            (Nat.mul_le_mul_left 6 hn)) hU) hP
        _ = 6*(s^2 * L^12) := by
          rw [hM, Nat.pow_two, show L^12 = L^7 * L * L^4 by
            rw [← Nat.pow_succ, ← Nat.pow_add]]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ss2)
    have small' := Nat.le_trans small
      (Nat.mul_le_mul_left (s^3) (Nat.pow_le_pow_right lp (show 9 ≤ 12 by decide)))
    have scale : 7*(s^3 * L^12) < L^13 := by
      rw [← Nat.mul_assoc, Nat.pow_succ L 12, Nat.mul_comm (L^12)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos lp)
    have last : L^13 ≤ M^2 := by
      rw [hM, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right lp (by decide)
    omega
  · have edge : 60*M*n*e*T ≤ 60*(s^3 * L^9) := by
      calc
        _ ≤ 60*M*s*s^2*T := Nat.mul_le_mul_right T (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ hn) (Nat.le_trans he (Nat.pow_le_pow_left hn 2)))
        _ = _ := by
          rw [hM, hT, Nat.pow_succ s 2, show L^9 = L^7 * L^2 from Nat.pow_add L 7 2]
          ac_rfl
    have single : 5*m*a^2 ≤ 35*(s^3 * L^9) := by
      calc
        _ ≤ 5*(7*s*M)*(s*L)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left 5
          (Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hn))))
          (Nat.pow_le_pow_left ha 2)
        _ = _ := by
          rw [hM, Nat.mul_pow, Nat.pow_succ s 2, show L^9 = L^7 * L^2 from Nat.pow_add L 7 2,
            show (35 : Nat) = 5*7 by decide]
          ac_rfl
    have scale : 384*(s^3 * L^9) < M*T*L := by
      rw [← Nat.mul_assoc, hM, hT, ← Nat.pow_add, Nat.mul_comm (L^(7+2))]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos lp)
    omega

#print axioms margins

end Gamma.Margins
