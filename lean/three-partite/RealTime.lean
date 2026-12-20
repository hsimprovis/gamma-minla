import Init.Data.Rat

/-!
# Real time via Dedekind cuts

A real number is a nonempty proper lower set of rationals without a
greatest element. Inclusion compares times. We need only addition,
embedding of natural numbers, and scaling by a natural number.
-/

namespace Gamma.Schedule

structure RealTime where
  lower : Rat → Prop
  inhabited : ∃ q, lower q
  proper : ∃ q, ¬ lower q
  down : ∀ {q r}, q < r → lower r → lower q
  rounded : ∀ {q}, lower q → ∃ r, q < r ∧ lower r

namespace RealTime

private theorem between {x y : Rat} (h : x < y) : ∃ t, x < t ∧ t < y := by
  refine ⟨(x + y) / 2, ?_⟩
  rw [Rat.lt_div_iff (by decide), Rat.div_lt_iff (by decide)]
  grind

def ofNat (n : Nat) : RealTime where
  lower q := q < (n : Rat)
  inhabited := ⟨(n : Rat) - 1, by grind⟩
  proper := ⟨n, Rat.lt_irrefl⟩
  down := by intros; grind
  rounded := between

instance : LE RealTime := ⟨fun x y => ∀ q, x.lower q → y.lower q⟩

theorem le_refl (x : RealTime) : x ≤ x := fun _ h => h

theorem le_trans {x y z : RealTime} (h : x ≤ y) (k : y ≤ z) : x ≤ z :=
  fun q hq => k q (h q hq)

theorem ofNat_le {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  change (∀ q : Rat, q < (m : Rat) → q < (n : Rat)) ↔ m ≤ n
  constructor
  · intro h
    by_cases hle : m ≤ n
    · exact hle
    · exact False.elim (Rat.lt_irrefl (h n (Rat.natCast_lt_natCast.mpr (by omega))))
  · intro h q hq
    have := Rat.natCast_le_natCast.mpr h
    grind

/-- Minkowski addition on the two lower cuts. -/
def add (x y : RealTime) : RealTime where
  lower q := ∃ a b, x.lower a ∧ y.lower b ∧ a + b = q
  inhabited := by
    obtain ⟨a, ha⟩ := x.inhabited
    obtain ⟨b, hb⟩ := y.inhabited
    exact ⟨a + b, a, b, ha, hb, rfl⟩
  proper := by
    obtain ⟨a, ha⟩ := x.proper
    obtain ⟨b, hb⟩ := y.proper
    refine ⟨a + b + 1, ?_⟩
    rintro ⟨u, v, hu, hv, eq⟩
    have h : ¬ a < u := fun lt => ha (x.down lt hu)
    have k : ¬ b < v := fun lt => hb (y.down lt hv)
    grind
  down := by
    rintro q r h ⟨a, b, ha, hb, eq⟩
    exact ⟨a, q - a, ha, y.down (by grind) hb, by grind⟩
  rounded := by
    rintro q ⟨a, b, ha, hb, rfl⟩
    obtain ⟨u, hu, hu'⟩ := x.rounded ha
    exact ⟨u + b, by grind, u, b, hu', hb, rfl⟩

instance : Add RealTime := ⟨add⟩

theorem add_mono {x y u v : RealTime} (h : x ≤ u) (k : y ≤ v) : x + y ≤ u + v := by
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, h _ ha, k _ hb, rfl⟩

private theorem ext {x y : RealTime} (h : ∀ q, x.lower q ↔ y.lower q) : x = y := by
  have e : x.lower = y.lower := funext fun q => propext (h q)
  cases x; cases y; congr

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply ext
  intro q
  change q < ((m + n : Nat) : Rat) ↔ ∃ a b, a < (m : Rat) ∧ b < (n : Rat) ∧ a + b = q
  rw [Rat.natCast_add]
  constructor
  · intro h
    obtain ⟨a, h₁, h₂⟩ := between (show q - (n : Rat) < (m : Rat) by grind)
    exact ⟨a, q - a, h₂, by grind, by grind⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    grind

def scale (x : RealTime) : Nat → RealTime
  | 0 => ofNat 0
  | k+1 => scale x k + x

theorem scale_mono {x y : RealTime} (h : x ≤ y) (k : Nat) : scale x k ≤ scale y k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact add_mono ih h

theorem scale_nat (m k : Nat) : scale (ofNat m) k = ofNat (k * m) := by
  induction k with
  | zero => simp [scale]
  | succ k ih => rw [scale, ih, Nat.succ_mul, ofNat_add]

end RealTime
end Gamma.Schedule
