import MachineCore

/-! Canonical little-endian binary numerals. The least significant bit
is stored at the root. Increment and truncated decrement each use one
fold over the digits. -/
namespace Gamma.Reduction.Machine

@[simp] theorem num_zero : Tree.num 0 = .nil := by rw [Tree.num, if_pos rfl]

theorem num_pos {n : Nat} (h : n ≠ 0) :
    Tree.num n = .node (.bit (n % 2 == 1)) (.num (n/2)) := by
  rw [Tree.num, if_neg h]

theorem num_ne_nil {n : Nat} (h : n ≠ 0) : Tree.num n ≠ .nil := by
  rw [num_pos h]
  nofun

theorem num_half (n : Nat) : (Tree.num n).right = Tree.num (n/2) := by
  by_cases h : n = 0
  · subst n
    simp [Tree.right]
  · rw [num_pos h, Tree.right]

theorem num_even {n : Nat} (h : n ≠ 0) :
    Tree.num (2*n) = .node (.bit false) (.num n) := by
  rw [num_pos (by omega), show 2*n % 2 = 0 by omega, show 2*n / 2 = n by omega]
  rfl

theorem num_odd (n : Nat) : Tree.num (2*n+1) = .node (.bit true) (.num n) := by
  rw [num_pos (by omega), show (2*n+1) % 2 = 1 by omega, show (2*n+1) / 2 = n by omega]
  rfl

theorem num_induction {motive : Nat → Prop}
    (zero : motive 0) (even : ∀ n, n ≠ 0 → motive n → motive (2*n))
    (odd : ∀ n, motive n → motive (2*n+1)) (n : Nat) : motive n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · exact h.symm ▸ zero
    have hh := ih (n/2) (by omega)
    rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with he | ho
    · exact he.symm ▸ even _ (by omega) hh
    · exact ho.symm ▸ odd _ hh

def Tree.readNum : Tree → Nat
  | .nil => 0
  | .node .nil t => 2*t.readNum
  | .node (.node _ _) t => 2*t.readNum + 1

theorem readNum_num (n : Nat) : (Tree.num n).readNum = n := by
  induction n using num_induction with
  | zero => rw [num_zero]; rfl
  | even n h ih => rw [num_even h]; change 2*(Tree.num n).readNum = _; rw [ih]
  | odd n ih => rw [num_odd]; change 2*(Tree.num n).readNum + 1 = _; rw [ih]

theorem num_injective : Function.Injective Tree.num := by
  intro m n h
  rw [← readNum_num m, h, readNum_num]

theorem num_size_log (n : Nat) : (Tree.num n).size ≤ 5*(n.log2+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · have hh := ih (n/2) (by omega)
      rw [num_pos (by omega), Tree.size, Nat.log2_def n, if_pos h]
      cases n % 2 == 1 <;> simp [Tree.bit, Tree.size] <;> omega
    · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [Tree.num, Tree.bit, Tree.size, Nat.log2_def]

theorem num_size (n : Nat) : (Tree.num n).size ≤ 5*(n+1) :=
  Nat.le_trans (num_size_log n) (Nat.mul_le_mul_left 5 (Nat.succ_le_succ (Nat.log2_le_self n)))

/-- Count dispatches of the iterator itself, excluding calls to its body. -/
def overhead : Tree → Nat
  | .nil => 1
  | .node _ b => overhead b + overhead b + 1

theorem overhead_num (n : Nat) : overhead (Tree.num n) ≤ 4*n+1 := by
  have aux : n ≠ 0 → overhead (Tree.num n) + 1 ≤ 4*n := by
    induction n using num_induction with
    | zero => simp
    | even n h ih =>
      rw [num_even h, overhead]
      have := ih h
      omega
    | odd n ih =>
      rw [num_odd, overhead]
      by_cases h : n = 0
      · subst n
        simp [overhead]
      · have := ih h
        omega
  by_cases h : n = 0
  · subst n
    simp [overhead]
  · have := aux h
    omega

private def oneBit : Code := .pair .nil .nil
private def tailDigits : Code := .comp .left .right
private def folded : Code := .comp .left (.comp .right .right)

/-- A low one propagates the carry, a low zero leaves the tail unchanged. -/
private def carry : Code :=
  .branch .left (.pair .nil folded) (.pair oneBit tailDigits)

def inc : Code := .comp (.fold (.pair oneBit .nil) carry) (.pair .id .nil)

/-- A low zero propagates the borrow. Dropping the sole digit of one
keeps the representation of zero canonical. -/
private def borrow : Code :=
  .branch .left (.branch tailDigits (.pair .nil tailDigits) .nil) (.pair oneBit folded)

def dec : Code := .comp (.fold .nil borrow) (.pair .id .nil)

private theorem inc_spec (n : Nat) :
    (inc.eval (Tree.num n)).1 = Tree.num (n+1) ∧
    (inc.eval (Tree.num n)).2 ≤ 100*(n+1) := by
  induction n using num_induction with
  | zero =>
    rw [num_zero, show 0+1 = 2*0+1 by rfl, num_odd, num_zero]
    decide
  | even n h ih =>
    rw [num_even h, num_odd]
    simp only [inc, carry, oneBit, folded, tailDigits, Code.eval, Tree.bit,
      Bool.false_eq_true, ↓reduceIte, Tree.left, Tree.right, foldRun] at ih ⊢
    exact ⟨trivial, by omega⟩
  | odd n ih =>
    rw [num_odd, show 2*n+1+1 = 2*(n+1) by omega, num_even (by omega)]
    simp only [inc, carry, oneBit, folded, tailDigits, Code.eval, Tree.bit,
      Bool.false_eq_true, ↓reduceIte, Tree.left, Tree.right, foldRun] at ih ⊢
    exact ⟨by rw [ih.1], by omega⟩

theorem inc_ok (n : Nat) : (inc.eval (Tree.num n)).1 = Tree.num (n+1) := (inc_spec n).1

theorem inc_time (n : Nat) : (inc.eval (Tree.num n)).2 ≤ 100*(n+1) := (inc_spec n).2

private theorem dec_spec (n : Nat) :
    (dec.eval (Tree.num n)).1 = Tree.num (n-1) ∧
    (dec.eval (Tree.num n)).2 ≤ 100*(n+1) := by
  induction n using num_induction with
  | zero =>
    rw [num_zero]
    decide
  | even n h ih =>
    rw [num_even h, show 2*n-1 = 2*(n-1)+1 by omega, num_odd]
    simp only [dec, borrow, oneBit, folded, tailDigits, Code.eval, Tree.bit,
      Bool.false_eq_true, ↓reduceIte, Tree.left, Tree.right, foldRun] at ih ⊢
    exact ⟨by rw [ih.1], by omega⟩
  | odd n ih =>
    rw [num_odd, Nat.add_sub_cancel]
    by_cases h : n = 0
    · subst n
      simp only [Nat.mul_zero, num_zero]
      decide
    rw [num_even h]
    have hn := num_ne_nil h
    cases e : Tree.num n with
    | nil => exact absurd e hn
    | node a b =>
      rw [e] at ih
      simp only [dec, borrow, oneBit, folded, tailDigits, Code.eval, Tree.bit,
        Bool.false_eq_true, ↓reduceIte, Tree.left, Tree.right, foldRun] at ih ⊢
      exact ⟨trivial, by omega⟩

theorem dec_ok (n : Nat) : (dec.eval (Tree.num n)).1 = Tree.num (n-1) := (dec_spec n).1

theorem dec_time (n : Nat) : (dec.eval (Tree.num n)).2 ≤ 100*(n+1) := (dec_spec n).2

end Gamma.Reduction.Machine
