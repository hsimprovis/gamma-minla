import CapGuard

/-! Reduce the potential lookup to bounded sums and natural division.
Equal left endpoints carry equal corrections. Their signed average
recovers this common value, with zero returned for an unused point. -/
namespace Cap.Windows
variable {m d : Nat} (W : Windows m d) (u : Fin m → Int)

theorem C_as_sum :
    (W.C u : Int) = sum m (fun i => ((W.lin u i).natAbs : Int)) := by
  unfold C sum tot
  induction List.finRange m with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem posCount {α : Type} (f : α → Nat) (k : Nat) (l : List α) :
    0 ≤ tot l (fun x => if f x = k then 1 else 0) ∧
    (∀ x ∈ l, f x = k → 0 < tot l (fun y => if f y = k then 1 else 0)) := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    simp only [tot, List.map_cons, List.sum_cons, List.mem_cons] at *
    constructor
    · split <;> omega
    · intro x hx he
      rcases hx with rfl | h
      · rw [if_pos he]; omega
      · have := ih.2 x h he; split <;> omega

private theorem dividePositive (a b : Int) (h : 0 < b) :
    (a*b).toNat / b.toNat = a.toNat := by
  by_cases ha : 0 ≤ a
  · rw [Int.toNat_mul ha (by omega), Nat.mul_div_cancel _ (by omega)]
  have := Int.mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (show 0 ≤ b by omega)
  rw [show (a*b).toNat = 0 by omega, Nat.zero_div]
  omega

def signedQuot (a b : Int) : Int :=
  ((a.toNat / b.toNat : Nat) : Int) - (((0-a).toNat / b.toNat : Nat) : Int)

theorem tilt_as_sum (hu : ∀ i j, W.a i = W.a j → u i = u j) (k : Nat) :
    signedQuot (sum m fun i => if W.a i = k then W.lin u i else 0)
      (sum m fun i => if W.a i = k then 1 else 0) = W.tilt u k := by
  let count := sum m fun i => if W.a i = k then 1 else 0
  have he : (sum m fun i => if W.a i = k then W.lin u i else 0) =
      W.tilt u k * count := by
    unfold count
    rw [← smul]
    apply scongr
    intro i
    by_cases h : W.a i = k
    · subst k; simp [W.tiltLeft u hu]
    · simp [h]
  rw [he]
  change signedQuot (W.tilt u k * count) count = W.tilt u k
  unfold tilt
  split
  next i h =>
    have hit := List.find?_some h
    have pos : 0 < count := (posCount W.a k (List.finRange m)).2 i (finMem i)
      (eq_of_beq hit)
    rw [signedQuot, Int.zero_sub, ← Int.neg_mul, dividePositive _ _ pos,
      dividePositive _ _ pos]
    omega
  · simp [signedQuot]

end Cap.Windows
