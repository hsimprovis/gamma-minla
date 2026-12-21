import CapWeight

/-! The common shift makes both job encodings positive with entries at
most twenty times the square of one more than the number of jobs. -/
namespace Cap.Windows
variable {m d : Nat} (W : Windows m d) (u : Fin m → Int)

private def sizePlus : Int := (m : Int) + (d * W.scale u : Nat) + 1

private theorem size_le_square :
    1 ≤ W.sizePlus u ∧ W.sizePlus u ≤ W.sizePlus u ^ 2 := by
  have pos : 1 ≤ W.sizePlus u := by unfold sizePlus; omega
  have h := Int.mul_le_mul_of_nonneg_left pos (show 0 ≤ W.sizePlus u by omega)
  simp only [Int.mul_one] at h
  exact ⟨pos, by simpa [Int.pow_succ] using h⟩

theorem shift_pos : 0 < W.shift u := by
  change 0 < 10 * W.sizePlus u ^ 2
  have := W.size_le_square u
  omega

private theorem pot_bound (hd : 0 < d) (t : Nat) (ht : t ≤ d * W.scale u) :
    -(3 * W.sizePlus u ^ 2) ≤ W.pot u t ∧ W.pot u t ≤ 3 * W.sizePlus u ^ 2 := by
  have aux := W.size_le_square u
  have s : W.scale u ≤ d * W.scale u := by
    simpa using Nat.mul_le_mul_right (W.scale u) (show 1 ≤ d from hd)
  have b : ((d * W.scale u : Nat) : Int) ≤ W.sizePlus u := by unfold sizePlus; omega
  have z : (W.C u : Int) ≤ W.scale u := by unfold scale; omega
  unfold pot
  split
  · have := W.tiltBound u (t / W.scale u)
    have small := Nat.div_le_self t (W.scale u)
    have lo : 0 ≤ ((t / W.scale u : Nat) : Int) * (t : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hi : ((t / W.scale u : Nat) : Int) * (t : Int) ≤ W.sizePlus u * W.sizePlus u := by
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_right (show ((t / W.scale u : Nat) : Int) ≤ W.sizePlus u by omega)
          (show 0 ≤ (t : Int) by omega))
        (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
    rw [Int.mul_assoc]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at *
    omega
  · omega

theorem signed_bounds (hd : 0 < d) (x : Job m (d * W.scale u)) :
    -W.shift u < W.signed u x ∧ W.signed u x < W.shift u := by
  have shift_eq : W.shift u = 10 * W.sizePlus u ^ 2 := rfl
  have := W.size_le_square u
  cases x with
  | inl i =>
    have ds : d ≤ d * W.scale u := by
      simpa using Nat.mul_le_mul_left d (show 1 ≤ W.scale u from W.positive u)
    have b : ((d * W.scale u : Nat) : Int) ≤ W.sizePlus u := by unfold sizePlus; omega
    have := W.price_bounds i
    simp only [signed]; omega
  | inr t =>
    have := W.pot_bound u hd t.val (by omega)
    have := W.pot_bound u hd (t.val+1) t.isLt
    simp only [signed]; omega

theorem weights_bounds (hd : 0 < d) (x : Job m (d * W.scale u)) :
    1 ≤ W.weights u x ∧ W.weights u x ≤ 2 * W.shift u := by
  have := W.signed_bounds u hd x
  unfold weights; omega

theorem durations_bounds (hd : 0 < d) (x : Job m (d * W.scale u)) :
    1 ≤ W.durations u x ∧ W.durations u x ≤ 2 * W.shift u := by
  have := W.signed_bounds u hd x
  unfold durations; omega

end Cap.Windows
