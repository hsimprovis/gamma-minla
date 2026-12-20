import SmallData
import PointModel

/-! Exact cancellation leaves only pairs involving edge probes and the layout residual. -/
namespace Gamma.Reduction.Small
variable {n : Nat}

theorem positiveT (n : Nat) : 0 < T n :=
  Nat.mul_pos (by decide) (by omega)

theorem positiveM (n : Nat) (E : Edges) : 0 < M n E :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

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
  have hh := Nat.mul_le_mul_right n (show half n ≤ 16*(1+n) by unfold half unit; omega)
  unfold L
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm (pairs g).length 13,
    Nat.mul_comm n (pairs g).length] at *
  omega

theorem P_mass (g : Graph n) : P n (pairs g) ≤ M n (pairs g) := by
  have he : 1+n+(pairs g).length ≤ (1+n)^2 := by
    have := Size.edge_bound g
    rw [Nat.pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  apply Nat.le_trans (P_le g)
  unfold M
  rw [Nat.pow_succ, Nat.mul_comm ((1+n)^2), ← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) he

theorem P_small (g : Graph n) (hs : (pairs g).length ≤ n) :
    P n (pairs g) ≤ 128*(1+n)^2 := by
  apply Nat.le_trans (P_le g)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (show 1+n+(pairs g).length ≤ 2*(1+n) by omega))
  rw [Nat.pow_two, show 128=64*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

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

theorem target_small (g : Graph n) (k : Nat) (hs : (pairs g).length ≤ n) :
    128 * target n k (pairs g) < (M n (pairs g))^2 := by
  let E := pairs g
  let s := 1+n
  have hp := P_small g hs
  have he : (E.map price).sum ≤ 130*s^3 := by
    apply Nat.le_trans (price_bound g)
    rw [Nat.pow_succ s 2, ← Nat.mul_assoc 130, Nat.mul_comm (pairs g).length]
    exact Nat.mul_le_mul_left _ (show (pairs g).length ≤ s by unfold s; omega)
  have h2 : s^2 ≤ s^3 := Nat.pow_le_pow_right (show 0<s by unfold s; omega) (by decide)
  have h1 : s ≤ s^3 := Nat.le_self_pow (by decide) _
  have hm : 128*(5*H n E + 2*G n E + (E.map price).sum + quarter n) < M n E := by
    have hq : quarter n ≤ 8*s := by unfold quarter unit s; omega
    change P n E ≤ 128*s^2 at hp
    unfold P at hp
    change _ < 16777216*s^3
    have : 0 < s := by unfold s; omega
    omega
  unfold target base
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 128 (Nat.sub_le _ _))
  rw [← Nat.mul_add,Nat.mul_left_comm 128, Nat.pow_two]
  exact Nat.mul_lt_mul_of_pos_left hm (positiveM _ _)

theorem belowBad (g : Graph n) (k : Nat) (hs : (pairs g).length ≤ n) :
    target n k (pairs g) < 2*(M n (pairs g))^2 := by
  have := target_small g k hs
  omega

theorem eps_small (g : Graph n) (hs : (pairs g).length ≤ n) :
    4*epsilon n (pairs g) < M n (pairs g)*quarter n := by
  let s := 1+n
  have hu : U n ≤ 64*s := by unfold U L s; omega
  have hq : s ≤ 2*quarter n := by unfold s quarter unit; omega
  have h : 0 < s^3*quarter n := Nat.mul_pos (Nat.pow_pos (by unfold s; omega))
    (by unfold quarter unit; omega)
  unfold epsilon
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.mul_le_mul
    (Nat.mul_le_mul hu (P_small g hs)) (Nat.le_trans hs (show n ≤ 2*quarter n by unfold s at hq; omega))))
  change 4*(64*s*(128*s^2)*(2*quarter n)) < 16777216*s^3*quarter n
  rw [show 4*(64*s*(128*s^2)*(2*quarter n)) = (4*64*128*2)*(s^3*quarter n) by
    rw [Nat.pow_succ s 2]; ac_rfl, Nat.mul_assoc 16777216]
  omega

theorem epsilon_lt (g : Graph n) (hs : (pairs g).length ≤ n) :
    epsilon n (pairs g) < M n (pairs g)*quarter n := by
  have := eps_small g hs
  omega

theorem total_bound (g : Graph n) :
    total (points n (pairs g)) ≤ 7*(1+n)*M n (pairs g) := by
  rw [total_points, Nat.mul_left_comm n 6, Nat.mul_add 7, Nat.add_mul, Nat.mul_assoc 7 n]
  have := P_mass g
  omega

def cSize := 264 + 513*7*67108864*16777216

theorem size_bound (g : Graph n) (k : Nat) :
    (reduction g k).size ≤ cSize*(1+n)^5 := by
  let s := 1+n
  have ha : 2*(2*(U n+2)) ≤ 264*s^5 := by
    apply Nat.le_trans (m := 264*s) (by unfold U L s; omega)
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hm : T n*total (points n (pairs g)) ≤ (7*67108864*16777216)*s^5 := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (total_bound g))
    change 67108864*s*(7*s*(16777216*s^3)) ≤ _
    apply Nat.le_of_eq
    rw [Nat.pow_succ s 4, Nat.pow_succ s 3]
    ac_rfl
  unfold reduction Instance.size
  rw [total_actual, show cSize = 264 + 513*(7*67108864*16777216) by decide,
    Nat.add_mul, Nat.mul_assoc 513]
  apply Nat.add_le_add ha
  change _ ≤ 513*((7*67108864*16777216)*s^5)
  omega

end Gamma.Reduction.Small
