import CapCost

namespace Cap.Windows
variable {m d : Nat} (W : Windows m d)
def price (i : Fin m) : Int := 2 * ((W.a i : Int) + W.b i)
def pick (z : Fin m → Bool) (i : Fin m) := if z i then W.b i else W.a i
def first (i j : Fin m) : Int :=
  if W.a i < W.a j then
    if W.a j < W.b i then
      if W.b i < W.b j then W.coeff i j else W.price j - W.price i
    else 0
  else 0
def second (i j : Fin m) : Int := if W.cross i j then -W.coeff i j else 0
def lin (u : Fin m → Int) (i : Fin m) :=
  u i + sum m (W.first i) + sum m (fun j => W.second j i)
def move (i j : Fin m) (rev : Bool) : Int :=
  if W.a i < W.a j ∧ rev then W.price i - W.price j else 0
def delta (z : Fin m → Bool) (i j : Fin m) : Int :=
  W.move i j (decide (W.pick z j < W.pick z i))
def zero (_ : Fin m) := false
theorem pair_formula (z : Fin m → Bool) (i j : Fin m) :
    W.delta z i j + (if z i then W.first i j else 0) +
      (if z j then W.second i j else 0) = W.pair z i j - W.pair zero i j := by
  have hi := W.lt i
  have hj := W.lt j
  have ha := W.apart j i
  have hb := W.sep i j
  simp only [delta, move, pick, first, second, cross, pair, zero, price, coeff, decide_eq_true_eq]
  cases z i <;> cases z j <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, and_true, and_false] <;> grind

theorem lin_copy {u : Fin m → Int} (hu : ∀ i j, W.a i = W.a j → u i = u j)
    (i j : Fin m) (ha : W.a i = W.a j) : W.lin u i = W.lin u j := by
  have hb := (W.sep i j (.inl ha)).2
  have hf : W.first i = W.first j := by
    funext k; simp [first, price, coeff,ha,hb]
  have hs : (fun k => W.second k i) = (fun k => W.second k j) := by
    funext k; simp [second,cross,coeff,ha,hb]
  simp only [lin, hf, hs, hu i j ha]

theorem total_formula (z : Fin m → Bool) (u : Fin m → Int) :
    sum m (fun i => (if z i then W.lin u i else 0) + sum m (W.delta z i)) =
    W.energy u z - W.energy u zero := by
  have expand (i : Fin m) :
      (if z i then W.lin u i else 0) =
      (if z i then u i else 0) + sum m (fun j => if z i then W.first i j else 0) +
      sum m (fun j => if z i then W.second j i else 0) := by
    cases z i <;> simp [lin, sconst]
  simp only [expand, energy, sadd]
  rw [sswap (fun i j => if z i then W.second j i else 0)]
  have h := scongr (n := m) fun i => scongr (n := m) fun j => W.pair_formula z i j
  simp only [sadd,ssub] at h
  have hz : sum m (fun i => if @zero m i then u i else 0) = 0 := by simp [zero,sconst]
  rw [hz]; omega

theorem price_bounds (i : Fin m) : 0 ≤ W.price i ∧ W.price i ≤ 4*(d : Int) := by
  have := W.lt i; have := W.bound i; unfold price; omega
end Cap.Windows
