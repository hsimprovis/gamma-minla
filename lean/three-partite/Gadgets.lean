import Std

/-!
# Dominance-energy gadgets

Coordinates in each theorem are relative to one gadget center. The label
true is R. Costs here are per unit bulk multiplicity. Multiply pair costs
inside one gadget by M² and costs involving a single probe by M.
-/

namespace Gamma.Gadgets

/-- Strict comparability in the product order, expressed by displacements. -/
abbrev comparable (x y : Int) : Prop :=
  (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

def magnitude (x : Int) : Int := if x < 0 then -x else x

/-- The geometric pair cost. Opposite labels incur zero. -/
def pairCost (x y : Int) (u v : Bool) : Int :=
  if u = v ∧ comparable x y then magnitude (if u then x else y) else 0

theorem pairCost_nonneg (x y : Int) (u v : Bool) : 0 ≤ pairCost x y u v := by
  unfold pairCost magnitude
  split <;> omega

inductive Corner | B | D | A | C deriving DecidableEq
open Corner

def xoff : Corner → Int | B => 2 | D => 4 | A => 6 | C => 8
def yoff : Corner → Int | B => 6 | D => 10 | A => 2 | C => 8
def count : Corner → Int | B => 1 | D => 2 | A => 2 | C => 1

def color (r : Bool) : Corner → Bool
  | B | A => r
  | D | C => !r

abbrev adjacent (u v : Corner) : Prop :=
  comparable (xoff u - xoff v) (yoff u - yoff v)

theorem pathGeometry : adjacent B D ∧ adjacent B C ∧ adjacent A C ∧
    ¬ adjacent B A ∧ ¬ adjacent D A ∧ ¬ adjacent D C := by decide

def internalPair (u v : Corner) (b c : Bool) : Int :=
  count u * count v * pairCost (xoff u - xoff v) (yoff u - yoff v) b c

def internalEnergy (b d a c : Bool) : Int :=
  internalPair B D b d + internalPair B A b a + internalPair B C b c +
  internalPair D A d a + internalPair D C d c + internalPair A C a c

/-- Inconsistent assignments cost at least two units of M². -/
theorem internalGap (b d a c : Bool) :
    if a = b ∧ c = !b ∧ d = !b then internalEnergy b d a c = 0
    else 2 ≤ internalEnergy b d a c := by
  cases b <;> cases d <;> cases a <;> cases c <;> decide

/-- Offsets of any path corner or local probe are between 0 and 10. -/
theorem distinctCenters (q x y u v : Int) (hq : 11 ≤ q)
    (hx : 0 ≤ x ∧ x ≤ 10) (hy : 0 ≤ y ∧ y ≤ 10)
    (hu : 0 ≤ u ∧ u ≤ 10) (hv : 0 ≤ v ∧ v ≤ 10) :
    ¬ comparable (q+x-u) (-q+y-v) := by
  unfold comparable
  omega

def term (x y : Int) (r t : Bool) (a : Corner) : Int :=
  count a * pairCost (x - xoff a) (y - yoff a) t (color r a)

def probe (x y : Int) (r t : Bool) : Int :=
  term x y r t B + term x y r t D + term x y r t A + term x y r t C

abbrev meets (x y : Int) (a : Corner) : Prop :=
  comparable (x - xoff a) (y - yoff a)

theorem localGeometry (a : Corner) : meets 5 0 a ↔ a = A ∨ a = C := by
  cases a <;> decide

theorem firstGeometry (q : Int) (hq : 11 ≤ q) (a : Corner) :
    meets (q+5) 4 a ↔ a = A := by
  cases a <;> simp [meets, comparable, xoff, yoff] <;> omega

theorem lastGeometry (p : Int) (hp : 11 ≤ p) (a : Corner) :
    meets 5 (p+4) a ↔ a = B ∨ a = D := by
  cases a <;> simp [meets, comparable, xoff, yoff] <;> omega

theorem interiorGeometry (q p : Int) (hq : 11 ≤ q) (hp : 11 ≤ p) (a : Corner) :
    meets (q+5) (p+4) a := by
  cases a <;> simp [meets, comparable, xoff, yoff] <;> omega

theorem localCost (r : Bool) :
    min (probe 5 0 r false) (probe 5 0 r true) = if r then 2 else 3 := by
  cases r <;> decide

/-- The edge probe meets A at the lower-index endpoint. -/
theorem firstCost (q : Int) (hq : 11 ≤ q) (r t : Bool) :
    probe (q+5) 4 r t = if t = r then (if t then 2*(q-1) else 4) else 0 := by
  cases r <;> cases t <;>
    simp (disch := omega) [probe, term, count, pairCost, comparable, xoff, yoff, color, magnitude] <;>
    omega

/-- The edge probe meets B and D at the higher-index endpoint. -/
theorem lastCost (q : Int) (hq : 11 ≤ q) (r t : Bool) :
    probe 5 (q+4) r t =
      if t = r then (if t then 3 else q-2) else (if t then 2 else 2*(q-6)) := by
  cases r <;> cases t <;>
    simp (disch := omega) [probe, term, count, pairCost, comparable, xoff, yoff, color, magnitude] <;>
    omega

/-- Each color class in an interior gadget has total multiplicity three. -/
theorem interiorCost (q p : Int) (hq : 11 ≤ q) (hp : 11 ≤ p) (r t : Bool) :
    probe (q+5) (p+4) r t =
      if t = r then (if t then 3*q+1 else 3*p+2)
      else (if t then 3*q-1 else 3*p-16) := by
  cases r <;> cases t <;>
    simp (disch := omega) [probe, term, count, pairCost, comparable, xoff, yoff, color, magnitude] <;>
    omega

abbrev outside (q p : Int) : Prop :=
  (q ≤ -11 ∧ 11 ≤ p) ∨ (p ≤ -11 ∧ 11 ≤ q)

theorem exteriorGeometry (q p : Int) (h : outside q p) (a : Corner) :
    ¬ meets (q+5) (p+4) a := by
  unfold outside at h
  cases a <;> simp [meets, comparable, xoff, yoff] <;> omega

theorem exteriorCost (q p : Int) (h : outside q p) (r t : Bool) :
    probe (q+5) (p+4) r t = 0 := by
  have hz (a : Corner) : term (q+5) (p+4) r t a = 0 := by
    have hu := exteriorGeometry q p h a
    unfold meets at hu
    simp [term, pairCost, hu]
  simp [probe, hz]

/-- The geometric test uses the original offsets. Only the prices are
rounded to the coordinate distances between centers. -/
def centerCost (q p : Int) (r t : Bool) : Int :=
  if p = 0 then (if t && r then 2*q else 0)
  else if q = 0 then (if t then 0 else if r then 2*p else p)
  else if q < 0 ∨ p < 0 then 0
  else if t then 3*q else 3*p

abbrev region (q p : Int) : Prop :=
  (11 ≤ q ∧ p = 0) ∨ (q = 0 ∧ 11 ≤ p) ∨ (11 ≤ q ∧ 11 ≤ p) ∨ outside q p

private theorem distance (a b L : Int) (hL : 11 ≤ L) (hab : a < b) :
    11 ≤ (b-a)*L := by
  have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ b-a by omega) (show 0 ≤ L by omega)
  omega

/-- An edge runs from i to j. The index k is an arbitrary gadget. -/
theorem indexRegion (i j k L : Int) (hij : i < j) (hL : 11 ≤ L) :
    region ((j-k)*L) ((k-i)*L) := by
  by_cases hki : k < i
  · have h := distance k i L hL hki
    have e : (k-i)*L = -((i-k)*L) := by grind
    exact .inr (.inr (.inr (.inr ⟨by omega, distance k j L hL (by omega)⟩)))
  by_cases hjk : j < k
  · have h := distance j k L hL hjk
    have e : (j-k)*L = -((k-j)*L) := by grind
    exact .inr (.inr (.inr (.inl ⟨by omega, distance i k L hL (by omega)⟩)))
  by_cases hi : k = i
  · subst k
    exact .inl ⟨distance i j L hL hij, by simp⟩
  by_cases hj : k = j
  · subst k
    exact .inr (.inl ⟨by simp, distance i j L hL hij⟩)
  exact .inr (.inr (.inl ⟨distance k j L hL (by omega), distance i k L hL (by omega)⟩))

theorem unitError (q p : Int) (h : region q p) (r t : Bool) :
    magnitude (probe (q+5) (p+4) r t - centerCost q p r t) ≤ 16 := by
  rcases h with ⟨hq, rfl⟩ | ⟨rfl, hp⟩ | ⟨hq, hp⟩ | h
  · simp only [Int.zero_add, firstCost _ hq]
    cases r <;> cases t <;> simp [centerCost, magnitude] <;> omega
  · simp only [Int.zero_add, lastCost _ hp]
    cases r <;> cases t <;> simp (disch := omega) [centerCost, magnitude] <;> omega
  · rw [interiorCost _ _ hq hp]
    cases r <;> cases t <;> simp (disch := omega) [centerCost, magnitude] <;> omega
  · rw [exteriorCost _ _ h]
    unfold outside at h
    simp (disch := omega) [centerCost, magnitude] <;> omega

theorem centerError (M q p : Int) (hm : 0 ≤ M) (h : region q p) (r t : Bool) :
    magnitude (M * probe (q+5) (p+4) r t - M * centerCost q p r t) ≤ 60*M := by
  let a := probe (q+5) (p+4) r t
  let b := centerCost q p r t
  have hh := unitError q p h r t
  change magnitude (a - b) ≤ 16 at hh
  change magnitude (M*a - M*b) ≤ 60*M
  unfold magnitude at hh ⊢
  have hl : -16 ≤ a-b := by omega
  have hu : a-b ≤ 16 := by omega
  have l := Int.mul_le_mul_of_nonneg_left hl hm
  have u := Int.mul_le_mul_of_nonneg_left hu hm
  rw [Int.mul_sub] at l u
  omega

/-- The interior cost is the same constant c under either probe label.
The residual cost is zero, q, or 2q, according to the two endpoint labels. -/
theorem edgeMinimum (c q : Int) (hq : 11 ≤ q) (r s : Bool) :
    min (c + centerCost q 0 r false + centerCost 0 q s false)
        (c + centerCost q 0 r true  + centerCost 0 q s true) =
      c + (if r then q else 0) + (if r && s then q else 0) := by
  cases r <;> cases s <;> simp (disch := omega) [centerCost] <;> omega

/-- Central price summed over interior indices 1 through n. The upper
endpoint is at d and the lower endpoint at 0 in relative index units. -/
def interiorSum (L d : Int) (r : Nat → Bool) (t : Bool) : Nat → Int
  | 0 => 0
  | n+1 => interiorSum L d r t n +
      centerCost ((d - (n+1 : Nat))*L) ((n+1 : Nat)*L) (r (n+1)) t

private theorem partialSum (L d : Int) (hL : 11 ≤ L) (r : Nat → Bool) (t : Bool)
    (n : Nat) (hn : (n : Int) < d) :
    2 * interiorSum L d r t n =
      3*L*n*(if t then 2*d-n-1 else (n : Int)+1) := by
  induction n with
  | zero => simp [interiorSum]
  | succ n ih =>
    have prev := ih (by omega)
    have hq := distance (n+1 : Nat) d L hL hn
    have hp : 11 ≤ ((n+1 : Nat) : Int)*L := by
      simpa using distance 0 (n+1 : Nat) L hL (by omega)
    have hc : centerCost ((d - (n+1 : Nat))*L) ((n+1 : Nat)*L) (r (n+1)) t =
        if t then 3*((d - (n+1 : Nat))*L) else 3*((n+1 : Nat)*L) := by
      unfold centerCost
      split <;> omega
    rw [interiorSum, hc, Int.mul_add, prev]
    cases t <;> simp <;> grind

theorem interiorTotal (L : Int) (hL : 11 ≤ L) (n : Nat) (r : Nat → Bool) (t : Bool) :
    interiorSum L ((n : Int)+1) r t n = (3*L*n*((n : Int)+1)) / 2 := by
  have h := partialSum L ((n : Int)+1) hL r t n (by omega)
  have eq : (if t then 2*((n : Int)+1)-n-1 else (n : Int)+1) = (n : Int)+1 := by omega
  rw [eq] at h
  omega

def actualInterior (L d : Int) (r : Nat → Bool) (t : Bool) : Nat → Int
  | 0 => 0
  | n+1 => actualInterior L d r t n +
      probe ((d - (n+1 : Nat))*L + 5) ((n+1 : Nat)*L + 4) (r (n+1)) t

private theorem interiorError (L d : Int) (hL : 11 ≤ L) (r : Nat → Bool) (t : Bool)
    (n : Nat) (hn : (n : Int) < d) :
    magnitude (actualInterior L d r t n - interiorSum L d r t n) ≤ 16*(n : Int) := by
  induction n with
  | zero => simp [actualInterior, interiorSum, magnitude]
  | succ n ih =>
    have prev := ih (by omega)
    have region' := indexRegion 0 d (n+1 : Nat) L (by omega) hL
    rw [Int.sub_zero] at region'
    have he := unitError _ _ region' (r (n+1)) t
    rw [actualInterior, interiorSum]
    unfold magnitude at prev he ⊢
    omega

/-- The actual per-unit energy of one edge probe meeting n interior gadgets,
with their orientations indexed from 0 through n+1. -/
def edgePrice (L : Int) (n : Nat) (r : Nat → Bool) (t : Bool) : Int :=
  let d := (n : Int)+1
  actualInterior L d r t n + probe (d*L+5) 4 (r 0) t + probe 5 (d*L+4) (r (n+1)) t

def predictedPrice (L : Int) (n : Nat) (r : Nat → Bool) : Int :=
  let d := (n : Int)+1
  (3*L*n*d) / 2 + (if r 0 then d*L else 0) + (if r 0 && r (n+1) then d*L else 0)

private theorem minError (a b c d e : Int) (h : magnitude (a-c) ≤ e)
    (h' : magnitude (b-d) ≤ e) : magnitude (min a b - min c d) ≤ e := by
  unfold magnitude at *
  omega

/-- Minimizing over a probe's two labels preserves the aggregate error bound. -/
theorem edgeApproximation (L : Int) (hL : 11 ≤ L) (n : Nat) (r : Nat → Bool) :
    magnitude (min (edgePrice L n r false) (edgePrice L n r true) -
      predictedPrice L n r) ≤ 16*((n : Int)+2) := by
  let d := (n : Int)+1
  let q := d*L
  let c := (3*L*n*d)/2
  let center := fun t => c + centerCost q 0 (r 0) t + centerCost 0 q (r (n+1)) t
  have hq : 11 ≤ q := by
    unfold q
    simpa using distance 0 d L hL (by unfold d; omega)
  have err (t : Bool) : magnitude (edgePrice L n r t - center t) ≤ 16*((n : Int)+2) := by
    have h₁ := unitError q 0 (.inl ⟨hq, rfl⟩) (r 0) t
    have h₂ := unitError 0 q (.inr (.inl ⟨rfl, hq⟩)) (r (n+1)) t
    have h₃ := interiorError L d hL r t n (by unfold d; omega)
    have eq : interiorSum L d r t n = c := interiorTotal L hL n r t
    rw [eq] at h₃
    rw [Int.zero_add] at h₁ h₂
    change magnitude (actualInterior L d r t n + probe (q+5) 4 (r 0) t +
      probe 5 (q+4) (r (n+1)) t - center t) ≤ _
    unfold center
    unfold magnitude at h₁ h₂ h₃ ⊢
    omega
  have eq : min (center false) (center true) = predictedPrice L n r :=
    edgeMinimum c q hq (r 0) (r (n+1))
  rw [← eq]
  exact minError _ _ _ _ _ (err false) (err true)

end Gamma.Gadgets
