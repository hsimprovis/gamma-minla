import CapPairs
namespace Cap.Windows
variable {m d : Nat} (W : Windows m d) (u : Fin m → Int)

theorem finMem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  refine List.mem_iff_getElem.mpr ⟨i.val, by simp, ?_⟩
  simp
theorem belowSum {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih => simp only [List.mem_cons, List.sum_cons] at *; grind

def C : Nat := ((List.finRange m).map fun i => (W.lin u i).natAbs).sum
theorem Cbound (i : Fin m) : -(W.C u : Int) ≤ W.lin u i ∧ W.lin u i ≤ (W.C u : Int) := by
  have mem : (W.lin u i).natAbs ∈ ((List.finRange m).map fun j => (W.lin u j).natAbs) :=
    List.mem_map.mpr ⟨i,finMem i,rfl⟩
  have h : (W.lin u i).natAbs ≤ W.C u := belowSum mem
  omega

def tilt (k : Nat) : Int :=
  match (List.finRange m).find? (fun i => W.a i == k) with
  | some i => W.lin u i
  | none => 0
theorem tiltBound (k : Nat) : -(W.C u : Int) ≤ W.tilt u k ∧ W.tilt u k ≤ W.C u := by
  unfold tilt; split
  · exact W.Cbound u _
  · omega
theorem tiltLeft (hu : ∀ i j, W.a i = W.a j → u i = u j) (i : Fin m) :
    W.tilt u (W.a i) = W.lin u i := by
  unfold tilt; split
  next j h =>
    have he := List.find?_some h
    exact W.lin_copy hu j i (eq_of_beq he)
  next h =>
    have := List.find?_eq_none.mp h i (finMem i)
    simp at this
theorem tiltRight (i : Fin m) : W.tilt u (W.b i) = 0 := by
  unfold tilt; split
  next j h =>
    have he := List.find?_some h
    exact False.elim (W.apart j i (eq_of_beq he))
  · rfl

def scale := 2 * W.C u + 8*d*m + 1
theorem positive : 0 < W.scale u := by unfold scale; omega

def scaled : Windows m (d * W.scale u) where
  a i := W.a i * W.scale u
  b i := W.b i * W.scale u
  lt i := Nat.mul_lt_mul_of_pos_right (W.lt i) (W.positive u)
  bound i := Nat.mul_le_mul_right _ (W.bound i)
  sep i j := by
    simp only [Nat.mul_right_cancel_iff (W.positive u)]
    exact W.sep i j
  apart i j := fun h => W.apart i j (Nat.eq_of_mul_eq_mul_right (W.positive u) h)

/-- A signed prefix potential. A common shift makes all job weights positive.
A cut inside a block pays a penalty instead of requiring a sorting argument. -/
def pot (t : Nat) : Int :=
  if t % W.scale u = 0 then
    2 * ((t / W.scale u : Nat) : Int) * t + W.tilt u (t / W.scale u)
  else -(W.scale u : Int)
theorem grid (k : Nat) :
    W.pot u (k * W.scale u) = 2 * (k : Int) * (k * W.scale u : Nat) + W.tilt u k := by
  simp [pot,Nat.mul_div_cancel _ (W.positive u)]

def raw (i : Fin m) (t : Nat) : Int := W.price i * t - W.pot u t
def extra (i : Fin m) (t : Nat) : Int :=
  W.raw u i t - W.raw u i ((W.scaled u).a i)
theorem onGrid (i : Fin m) (k : Nat) :
    W.extra u i (k * W.scale u) =
    2 * (W.scale u : Int) * ((k : Int) - W.a i) * ((W.b i : Int) - k) +
    W.tilt u (W.a i) - W.tilt u k := by
  simp only [extra, raw, scaled, grid, price, Int.natCast_mul]
  grind

theorem exact_end (hu : ∀ i j, W.a i = W.a j → u i = u j) (z : Fin m → Bool) (i : Fin m) :
    W.extra u i ((W.scaled u).pick z i) = if z i then W.lin u i else 0 := by
  unfold pick
  cases z i
  · simp [extra]
  · simp only [↓reduceIte]
    change W.extra u i (W.b i * W.scale u) = _
    rw [onGrid, tiltLeft _ _ hu, tiltRight]
    simp

theorem interior (i : Fin m) (t : Nat) (ha : (W.scaled u).a i < t)
    (hb : t < (W.scaled u).b i) : 8*(d : Int)*m ≤ W.extra u i t := by
  change W.a i * W.scale u < t at ha
  change t < W.b i * W.scale u at hb
  have pos := W.positive u
  have A := W.tiltBound u (W.a i)
  have S : (W.scale u : Int) = 2 * (W.C u : Int) + 8*(d : Int)*m + 1 := by
    simp [scale]
  by_cases h : t % W.scale u = 0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
    rw [Nat.mul_comm] at hk
    subst t
    rw [onGrid]
    have B := W.tiltBound u k
    have l := Nat.lt_of_mul_lt_mul_right ha
    have r := Nat.lt_of_mul_lt_mul_right hb
    have l' : 1 ≤ (k : Int) - W.a i := by omega
    have r' : 1 ≤ (W.b i : Int) - k := by omega
    have e := Int.mul_le_mul_of_nonneg_left l' (show 0 ≤ 2*(W.scale u : Int) by omega)
    have f := Int.mul_le_mul_of_nonneg_left r' (show 0 ≤ 2*(W.scale u : Int)*((k:Int) - W.a i) by omega)
    omega
  · unfold extra raw
    change _ - (W.price i * (W.a i * W.scale u : Nat) - W.pot u (W.a i * W.scale u)) ≥ _
    rw [grid, show W.pot u t = -(W.scale u : Int) by simp [pot,h]]
    have h1 := Int.mul_le_mul_of_nonneg_left (show ((W.a i * W.scale u : Nat) : Int) ≤ t by omega) (W.price_bounds i).1
    have h2 : 0 ≤ 2*(W.a i : Int) * (W.a i * W.scale u : Nat) :=
      Int.mul_nonneg (by omega) (by omega)
    omega
end Cap.Windows
