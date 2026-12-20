import SmallData
import PointModel

/-! Exact cancellation leaves only pairs involving edge probes and the layout residual. -/
namespace Gamma.Reduction.Small
variable {n : Nat}

theorem positiveT (n : Nat) : 0 < T n :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

theorem positiveM (n : Nat) (E : Edges) : 0 < M n E :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))

theorem total_pos (g : Graph n) (hn : 0 < n) : 0 < total (points n (pairs g)) := by
  rw [total_points]
  exact Nat.add_pos_left (Nat.mul_pos hn (Nat.mul_pos (by decide) (positiveM _ _))) _

private theorem sum_bound {α : Type} (l : List α) (f : α → Nat) (a : Nat)
    (h : ∀ x ∈ l, f x ≤ a) : (l.map f).sum ≤ l.length * a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (List.mem_cons.mpr (.inr hy)))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem rebate_sum (a j : Nat) (hj : j < n) (xs : List Nat) (hx : xs.Nodup) :
    (xs.map (fun i => rebate i (a,j))).sum ≤ 9*xs.length + (if a ∈ xs then 4*n+13 else 0) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hx
    specialize ih hb
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
    by_cases hi : a=i
    · subst a
      simp only [if_neg ha] at ih
      rw [if_pos (Or.inl rfl), show rebate i (i,j) = 4*(j-i-1)+13 by simp [rebate]]
      omega
    · have hm : rebate i (a,j) ≤ 9 := by simp [rebate, hi]; split <;> (try split) <;> omega
      simp only [hi, false_or]
      omega

private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons y ys ih => simpa using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys hi =>
      simp only [List.map_cons, List.sum_cons] at *
      omega

theorem P_le (g : Graph n) :
    P n (pairs g) ≤ 64*(1+n)*(1+n+(pairs g).length) := by
  have hw : ((weighted g).map IS.Edge.w).sum ≤ (pairs g).length*n := by
    rw [← weighted_pairs]
    simp only [List.length_map]
    apply sum_bound
    intro e he
    have hw := ((weighted_spec g e).mp he).2.2
    have hv := e.v.isLt
    omega
  have hg : G n (pairs g) ≤ (pairs g).length * (13*n+13) := by
    unfold G bonus
    rw [sum_swap _ _ rebate]
    apply sum_bound
    rintro ⟨a,j⟩ he
    have h := rebate_sum a j (Geo.in_pairs g a j he).2 _ (List.nodup_range (n:=n))
    rw [List.length_range, if_pos (List.mem_range.mpr (Nat.lt_trans (Geo.in_pairs g a j he).1 (Geo.in_pairs g a j he).2))] at h
    omega
  unfold P
  rw [H_eq]
  unfold half L
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm (pairs g).length 13,
    Nat.mul_comm n (pairs g).length] at *
  omega

theorem P_mass (g : Graph n) : P n (pairs g) ≤ M n (pairs g) := by
  apply Nat.le_trans (P_le g)
  unfold M
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))
    (Nat.le_self_pow (by decide) _)

private theorem price_bound (g : Graph n) :
    ((pairs g).map price).sum ≤ (pairs g).length * (130*(1+n)^2) := by
  apply sum_bound
  rintro ⟨i,j⟩ he
  have hj := (Geo.in_pairs g i j he).2
  have hh := Nat.mul_le_mul (show j-i ≤ 1+n by omega) (show j-i-1 ≤ 1+n by omega)
  have hs : 1+n ≤ (1+n)^2 := Nat.le_self_pow (by decide) _
  rw [← Nat.pow_two] at hh
  simp only [price,choose2]
  omega

theorem belowBad (g : Graph n) (k : Nat) :
    target n k (pairs g) < 2*(M n (pairs g))^2 := by
  let E := pairs g
  let s := 1+n
  let z := s+E.length
  have hp : P n E ≤ 64*(s^2*z^2) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (P_le g) (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)) (Nat.le_self_pow (by decide) _))
  have he : (E.map price).sum ≤ 130*(s^2*z^2) := by
    rw [← Nat.mul_assoc,Nat.mul_comm]
    exact Nat.le_trans (price_bound g) (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_self_pow (by decide) _)))
  have h : 0 < s^2*z^2 := Nat.mul_pos (Nat.pow_pos (by unfold s; omega))
    (Nat.pow_pos (by unfold z s; omega))
  have hm : 5*H n E + 2*G n E + (E.map price).sum + 8 < 2*M n E := by
    unfold P at hp
    change _ < 2*(4096*s^2*z^2)
    rw [Nat.mul_assoc 4096]
    omega
  apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
  change M n E * _ + M n E * 32 / 4 < 2*(M n E)^2
  rw [show M n E * 32 / 4 = M n E * 8 by omega, ← Nat.mul_add,
    Nat.pow_two, Nat.mul_left_comm 2]
  exact Nat.mul_lt_mul_of_pos_left hm (positiveM _ _)

private theorem total_bound (g : Graph n) :
    total (points n (pairs g)) ≤ 7*(1+n)*M n (pairs g) := by
  rw [total_points, Nat.mul_left_comm n 6, Nat.mul_add 7, Nat.add_mul, Nat.mul_assoc 7 n]
  have := P_mass g
  omega

theorem gap (g : Graph n) :
    let bs := points n (pairs g)
    let t := T n
    let A := 2*(U n+2)
    t^2*epsilon n (pairs g) + 5*(t*total bs)*A^2 < t^2*(M n (pairs g)*quarter n) := by
  let E := pairs g
  let s := 1+n
  let z := s+E.length
  let m := M n E
  let t := T n
  have hu : U n ≤ 64*s := by unfold U L s; omega
  have ha : 2*(U n+2) ≤ 132*s := by unfold s at *; omega
  have he : epsilon n E ≤ m := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hu (P_le g))
      (show E.length ≤ z by unfold z; omega))
    change 64*s*(64*s*z)*z ≤ 4096*s^2*z^2
    rw [show 4096 = 64*64 by decide, Nat.pow_two, Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  have hr : 5*(t*total (points n E))*(2*(U n+2))^2 ≤ 3*(t^2*m) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 5
      (Nat.mul_le_mul_left t (total_bound g))) (Nat.pow_le_pow_left ha 2))
    calc
      _ = (5*7*132^2*s^3)*(t*m) := by
        change 5*(t*(7*s*m))*(132*s)^2 = _
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
        ac_rfl
      _ ≤ (3*262144*s^3)*(t*m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = 3*(t^2*m) := by
        rw [Nat.mul_assoc 3 262144, Nat.pow_two]
        change 3*t*(t*m) = _
        ac_rfl
  have hm : 0 < t^2*m := Nat.mul_pos (Nat.pow_pos (positiveT _)) (positiveM _ _)
  have hx := Nat.mul_le_mul_left (t^2) he
  dsimp only
  change t^2*epsilon n E + 5*(t*total (points n E))*(2*(U n+2))^2 < t^2*(m*8)
  rw [← Nat.mul_assoc (t^2) m]
  omega

def cSize := 264 + 513*7*262144*4096

theorem size_sensitive (g : Graph n) (k : Nat) :
    (reduction g k).size ≤ cSize*(1+n)^6*(1+n+(pairs g).length)^2 := by
  let s := 1+n
  let z := s+(pairs g).length
  have hs : 0 < s := by unfold s; omega
  have hz : 0 < z := by unfold z; omega
  have ha : 2*(2*(U n+2)) ≤ 264*(s^6*z^2) := by
    apply Nat.le_trans (m := 264*s) (by unfold U L s; omega)
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_self_pow (by decide) _)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hz)))
  have hm : T n*total (points n (pairs g)) ≤ (7*262144*4096)*(s^6*z^2) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (total_bound g))
    change 262144*s^3*(7*s*(4096*s^2*z^2)) ≤ _
    apply Nat.le_of_eq
    rw [show s^6 = s^3*s*s^2 by rw [← Nat.pow_succ, ← Nat.pow_add]]
    ac_rfl
  unfold reduction Instance.size
  rw [total_actual, Nat.mul_assoc cSize, show cSize = 264 + 513*(7*262144*4096) by decide,
    Nat.add_mul, Nat.mul_assoc 513]
  apply Nat.add_le_add ha
  change _ ≤ 513*((7*262144*4096)*(s^6*z^2))
  omega

/-- The output of this construction really contains all six core units at each site. -/
theorem size_lower (g : Graph n) (k : Nat) :
    (513*6*262144*4096)*n*(1+n)^5*(1+n+(pairs g).length)^2 ≤ (reduction g k).size := by
  unfold reduction Instance.size
  rw [total_actual,total_points]
  let m := T n * (n * (6*M n (pairs g)))
  have he : (513*6*262144*4096)*n*(1+n)^5*(1+n+(pairs g).length)^2 = 513*m := by
    unfold m T M
    rw [show (1+n)^5 = (1+n)^3*(1+n)^2 by rw [← Nat.pow_add]]
    ac_rfl
  rw [he]
  have hm : m ≤ T n*(n*(6*M n (pairs g)) + P n (pairs g)) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  omega

theorem size_bound (g : Graph n) (k : Nat) :
    (reduction g k).size ≤ cSize*(1+n)^10 := by
  have he : 1+n+(pairs g).length ≤ (1+n)^2 := by
    have := Size.edge_bound g
    rw [Nat.pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  apply Nat.le_trans (size_sensitive g k)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2))
  rw [← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_refl _

theorem sparse_bound (g : Graph n) (k c : Nat) (h : (pairs g).length ≤ c*n) :
    (reduction g k).size ≤ cSize*(1+c)^2*(1+n)^8 := by
  have he : 1+n+(pairs g).length ≤ (1+c)*(1+n) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  apply Nat.le_trans (size_sensitive g k)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2))
  rw [Nat.mul_pow, Nat.mul_mul_mul_comm, ← Nat.pow_add]
  exact Nat.le_refl _

end Gamma.Reduction.Small
