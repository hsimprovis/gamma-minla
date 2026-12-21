import CapCuts
namespace Cap.Windows
open Classical
variable {m d : Nat} (W : Windows m d) (u : Fin m → Int) (E : (W.scaled u).Ext)
noncomputable def bits (i : Fin m) : Bool := decide (E.cut i = (W.scaled u).b i)
noncomputable def loss (i : Fin m) : Int :=
  if E.cut i = (W.scaled u).pick (W.bits u E) i then 0 else 4*d
noncomputable def changePair (i j : Fin m) : Int :=
  W.move i j (decide (E.lt (.inl j) (.inl i)))
noncomputable def difference : Int :=
  sum m (fun i => W.extra u i (E.cut i) + sum m (W.changePair u E i))

theorem goodPair (z : Fin m → Bool) (i j : Fin m)
    (hi : E.cut i = (W.scaled u).pick z i)
    (hj : E.cut j = (W.scaled u).pick z j) :
    W.delta z i j = W.changePair u E i j := by
  by_cases h : W.a i < W.a j
  · have neq : W.pick z i ≠ W.pick z j := by
      have := W.apart i j
      have := W.apart j i
      have := W.sep i j
      unfold pick; grind
    have mul (k : Fin m) : (W.scaled u).pick z k = W.pick z k * W.scale u := by
      simp [pick,scaled]; split <;> rfl
    rw [mul] at hi hj
    have rat : E.lt (.inl j) (.inl i) ↔ W.pick z j < W.pick z i := by
      constructor
      · intro hji
        have ht : ¬ W.pick z i < W.pick z j := by
          intro hh; apply E.asymm hji; apply E.earlier; rw [hi,hj]
          exact Nat.mul_lt_mul_of_pos_right hh (W.positive u)
        omega
      · intro hji; apply E.earlier; rw [hi,hj]
        exact Nat.mul_lt_mul_of_pos_right hji (W.positive u)
    simp [changePair,delta,rat]
  · simp [delta,changePair,move,h]

theorem badPair (i j : Fin m) :
    W.delta (W.bits u E) i j ≤ W.changePair u E i j + W.loss u E i + W.loss u E j := by
  have := W.price_bounds i
  have := W.price_bounds j
  unfold loss
  split
  next hi =>
    split
    next hj => rw [goodPair _ _ E _ _ _ hi hj]; omega
    next => unfold delta changePair move; grind
  next => unfold delta changePair move; grind

theorem badSingle (hu : ∀ i j, W.a i = W.a j → u i = u j) (i : Fin m) :
    (if W.bits u E i then W.lin u i else 0) + (m : Int)*W.loss u E i + (m : Int)*W.loss u E i ≤
    W.extra u i (E.cut i) := by
  unfold loss
  by_cases h : E.cut i = (W.scaled u).pick (W.bits u E) i
  · simp only [if_pos h]; rw [h, W.exact_end u hu]; simp
  · rw [if_neg h]
    have he : W.bits u E i = false := by
      unfold bits at *; simp [pick] at *; grind
    have ha := E.inside i
    have hi := W.interior u i (E.cut i) (by simp [pick,he] at h; omega)
      (by simp [bits] at he; omega)
    rw [he]; simp only [Bool.false_eq_true,↓reduceIte]
    have : (0:Int) + m*(4*(d : Int)) + m*(4*(d : Int)) = 8*(d : Int)*m := by grind
    omega

theorem roundDown (hu : ∀ i j, W.a i = W.a j → u i = u j) :
    W.energy u (W.bits u E) - W.energy u zero ≤ W.difference u E := by
  rw [← W.total_formula]
  have h := smono fun i => smono fun j => W.badPair u E i j
  have g := smono fun i => W.badSingle u E hu i
  simp only [sadd,sconst,smul] at h g
  simp only [difference,sadd]
  omega
theorem realize (hu : ∀ i j, W.a i = W.a j → u i = u j) (z : Fin m → Bool) :
    W.difference u ((W.scaled u).endpoint z false) = W.energy u z - W.energy u zero := by
  rw [← W.total_formula]; apply scongr; intro i
  congr 1
  · rw [endCut,exact_end _ _ hu]
  · exact scongr fun j => (W.goodPair u _ z i j (endCut _ _ _) (endCut _ _ _)).symm
end Cap.Windows
