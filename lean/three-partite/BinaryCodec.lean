import Std

/-!
# Binary arithmetic with a bit-column cost

Words are little-endian and may have high zero bits. The fixed-width
codec is for inputs and outputs. Arithmetic uses lists directly and
retains all significant bits. A charge counts constant-size steps on
bits and list cells, including the terminal step of each recursion.
The natural-number counter is instrumentation, not part of the data.
-/
namespace Gamma.Reduction.Binary

def encode : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, x => (x % 2 == 1) :: encode w (x / 2)

def decode : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * decode bs

@[simp] theorem length_encode (w x : Nat) : (encode w x).length = w := by
  induction w generalizing x <;> simp_all [encode]

theorem decode_encode {w x : Nat} (h : x < 2^w) : decode (encode w x) = x := by
  induction w generalizing x with
  | zero => simp only [Nat.pow_zero] at h; simp [encode, decode]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at h
    rw [encode, decode, ih (x := x / 2) (by omega)]
    cases e : x % 2 == 1 <;> simp at e ⊢ <;> omega

theorem decode_lt (xs : List Bool) : decode xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [List.length_cons, Nat.pow_succ, decode]
    cases a <;> simp <;> omega

theorem encode_decode (xs : List Bool) : encode xs.length (decode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, encode, decode]
    have lo : (a.toNat + 2 * decode xs) % 2 = a.toNat := by cases a <;> simp <;> omega
    have hi : (a.toNat + 2 * decode xs) / 2 = decode xs := by cases a <;> simp <;> omega
    rw [lo, hi, ih]
    cases a <;> rfl

private def carry (a b c : Bool) : Bool :=
  (a && b) || ((a ^^ b) && c)

private def column (a b c : Bool) (r : List Bool × Nat) : List Bool × Nat :=
  ((a ^^ b ^^ c) :: r.1, r.2 + 1)

private theorem digit (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2 * (carry a b c).toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Ripple-carry addition, padding the shorter operand with zeros. -/
def add : List Bool → List Bool → Bool → List Bool × Nat
  | [], [], c => (if c then [true] else [], 1)
  | a :: xs, [], c => column a false c (add xs [] (carry a false c))
  | [], b :: ys, c => column false b c (add [] ys (carry false b c))
  | a :: xs, b :: ys, c => column a b c (add xs ys (carry a b c))

theorem decode_add (xs ys : List Bool) (c : Bool) :
    decode (add xs ys c).1 = decode xs + decode ys + c.toNat := by
  fun_induction add xs ys c with
  | case1 c => cases c <;> simp [decode]
  | case2 a xs c ih =>
    have h := digit a false c
    simp only [column, decode, ih, Bool.toNat_false] at *
    omega
  | case3 b ys c ih =>
    have h := digit false b c
    simp only [column, decode, ih, Bool.toNat_false] at *
    omega
  | case4 a xs b ys c ih =>
    have h := digit a b c
    simp only [column, decode, ih] at *
    omega

theorem add_cost (xs ys : List Bool) (c : Bool) :
    (add xs ys c).2 = max xs.length ys.length + 1 := by
  fun_induction add xs ys c <;> simp only [column, List.length_cons, List.length_nil] at * <;> omega

theorem add_length (xs ys : List Bool) (c : Bool) :
    (add xs ys c).1.length ≤ max xs.length ys.length + 1 := by
  fun_induction add xs ys c with
  | case1 c => cases c <;> simp
  | _ => simp only [column, List.length_cons, List.length_nil] at *; omega

/-- Schoolbook multiplication. Double the higher rows by prepending
a zero. Only a set low bit requires adding the multiplicand. -/
def mul : List Bool → List Bool → List Bool × Nat
  | [], _ => ([], 1)
  | a :: xs, ys =>
    let p := mul xs ys
    if a then
      let r := add ys (false :: p.1) false
      (r.1, p.2 + r.2 + 1)
    else (false :: p.1, p.2 + 1)

theorem decode_mul (xs ys : List Bool) :
    decode (mul xs ys).1 = decode xs * decode ys := by
  induction xs with
  | nil => simp [mul, decode]
  | cons a xs ih =>
    cases a <;> simp [mul, decode_add, decode, ih, Nat.add_mul, Nat.mul_assoc]

/-- A row adds at most one shift bit and one carry bit. -/
theorem mul_length (xs ys : List Bool) :
    (mul xs ys).1.length ≤ ys.length + 2 * xs.length := by
  induction xs with
  | nil => simp [mul]
  | cons a xs ih =>
    have h := add_length ys (false :: (mul xs ys).1) false
    cases a <;> simp [mul] at h ⊢ <;> omega

private theorem row_cost {xs ys : List Bool} {w : Nat} (hx : xs.length ≤ w)
    (hy : ys.length ≤ w) : (mul xs ys).2 ≤ xs.length * (3*w + 3) + 1 := by
  induction xs with
  | nil => simp [mul]
  | cons a xs ih =>
    rw [List.length_cons] at hx
    have h := ih (by omega)
    have hp := mul_length xs ys
    rw [List.length_cons, Nat.succ_mul]
    cases a <;> simp [mul, add_cost] <;> omega

theorem mul_cost {xs ys : List Bool} {w : Nat} (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    (mul xs ys).2 ≤ 3 * (w+1)^2 := by
  have h := Nat.mul_le_mul_right (3*w + 3) hx
  apply Nat.le_trans (row_cost hx hy)
  apply Nat.le_trans (Nat.add_le_add_right h 1)
  rw [Nat.pow_two, Nat.mul_add w (3*w), Nat.mul_left_comm w 3 w]
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm w 3]
  omega

/-- The same quadratic budget covers either operation on two words
of at most w bits, including empty words. -/
theorem quadratic {xs ys : List Bool} {w : Nat} (hx : xs.length ≤ w) (hy : ys.length ≤ w)
    (c : Bool) :
    (add xs ys c).2 ≤ 3 * (w+1)^2 ∧ (mul xs ys).2 ≤ 3 * (w+1)^2 := by
  refine ⟨?_, mul_cost hx hy⟩
  rw [add_cost, Nat.pow_two, Nat.succ_mul w (w+1)]
  omega

#print axioms decode_encode
#print axioms decode_add
#print axioms decode_mul
#print axioms quadratic

end Gamma.Reduction.Binary
