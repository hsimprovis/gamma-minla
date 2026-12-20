import SmallData
import Margins

/-! # Numerical margins and size after multiplying all point counts by T -/

namespace Gamma.Reduction.Small

variable {n : Nat}

private theorem L_ge_two (n : Nat) : 2 ≤ L n := by
  have : 0 < (n+3)^3 := Nat.pow_pos (by omega)
  rw [L_eq]
  omega

private theorem A_le (n : Nat) : U n + 2 ≤ (n+3) * L n := by
  rw [Nat.succ_mul (n+2)]
  exact Nat.add_le_add_left (L_ge_two n) _

private theorem P_le (g : Graph n) : P n (pairs g) ≤ L n ^ 2 := by
  have hl := L_ge_two n
  have hhalf : half n ≤ L n := by rw [L_half]; omega
  have he : (pairs g).length ≤ L n * (n*n) :=
    Nat.le_trans (Size.edge_bound g) (Nat.le_mul_of_pos_left _ (by omega))
  have hn : n ≤ n+3 := by omega
  have h1 : n ≤ (n+3)^3 := Nat.le_trans hn (by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right
      (show 0 < n+3 by omega) (show 1 ≤ 3 by decide))
  have h2 : n*n ≤ (n+3)^3 := by
    rw [← Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_left hn 2)
      (Nat.pow_le_pow_right (by omega) (by decide))
  have h3 : n*n*n ≤ (n+3)^3 := by
    rw [← Nat.pow_two, ← Nat.pow_succ]
    exact Nat.pow_le_pow_left hn 3
  unfold P
  rw [H_eq, Nat.pow_two]
  calc
    _ ≤ L n*n + L n*(n*n*n) + L n*(n*n) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right n hhalf)
        (Nat.mul_le_mul_left _ (Size.weights_bound g))) he
    _ = L n * (n + n*n*n + n*n) := by simp only [Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [L_eq]; omega)

theorem total_pos (g : Graph n) (hn : 0 < n) : 0 < total (points n (pairs g)) := by
  rw [total_points]
  have hl := L_ge_two n
  have hm : 0 < M n (pairs g) := Nat.pow_pos (show 0 < L n by omega)
  exact Nat.add_pos_left (Nat.mul_pos hn (Nat.mul_pos (by decide) hm)) _

private theorem scaled_M (n : Nat) (E : Edges) : T n * M n E = (L n)^7 :=
  (Nat.pow_add (L n) 2 5).symm

private theorem scaled_total_eq (n t m : Nat) :
    t * (n * (6*m) + n*m) = 7*n*(t*m) := by
  rw [← Nat.mul_assoc n 6, ← Nat.add_mul, ← Nat.mul_succ n 6]
  ac_rfl

private theorem scaled_total (g : Graph n) :
    T n * total (points n (pairs g)) ≤ 7*n*(T n * M n (pairs g)) := by
  have hp : P n (pairs g) ≤ n*M n (pairs g) := by
    by_cases hn : n = 0
    · subst n
      simp [P, H, pairs]
    have hl := L_ge_two n
    have hm : (L n)^2 ≤ M n (pairs g) :=
      Nat.pow_le_pow_right (show 0 < L n by omega) (show 2 ≤ 5 by decide)
    exact Nat.le_trans (P_le g) (Nat.le_trans hm (Nat.le_mul_of_pos_left _ (by omega)))
  rw [total_points]
  calc
    _ ≤ T n * (n * (6*M n (pairs g)) + n*M n (pairs g)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)
    _ = _ := scaled_total_eq n (T n) (M n (pairs g))

private theorem scaled_margins (g : Graph n) :
    let m := T n * M n (pairs g)
    let p := T n * P n (pairs g)
    6*n*m*U n*p + U n*p^2 < 2*m^2 ∧
    4*(60*m*n*(pairs g).length*T n + U n*p^2 +
      5*(T n*total (points n (pairs g)))*(U n+2)^2) < m*T n*L n := by
  have hp : T n * P n (pairs g) ≤ (L n)^4 := by
    rw [show (L n)^4 = (L n)^2 * (L n)^2 from Nat.pow_add _ 2 2]
    exact Nat.mul_le_mul_left _ (P_le g)
  exact Margins.margins rfl (L_eq n) (scaled_M n (pairs g)) rfl
    (Nat.le_trans (Nat.le_add_right _ 2) (A_le n)) (A_le n) hp (scaled_total g)
    (by rw [Nat.pow_two]; exact Size.edge_bound g)

theorem core_dominance (g : Graph n) :
    let m := M n (pairs g)
    6*n*m*U n*P n (pairs g) + U n*(P n (pairs g))^2 < 2*m^2 := by
  apply Nat.lt_of_mul_lt_mul_left (a := (T n)^2)
  calc
    _ = 6*n*(T n*M n (pairs g))*U n*(T n*P n (pairs g)) +
        U n*(T n*P n (pairs g))^2 := by
      rw [Nat.mul_add, Nat.mul_pow, Nat.pow_two (T n)]
      ac_rfl
    _ < _ := (scaled_margins g).1
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

theorem gap (g : Graph n) :
    let bs := points n (pairs g)
    let t := T n
    let A := U n+2
    t^2*epsilon n (pairs g) + 5*(t*total bs)*A^2 < t^2*(M n (pairs g)*quarter n) := by
  have hL : L n = 4 * quarter n := by unfold L quarter; omega
  have he : (T n)^2*epsilon n (pairs g) =
      60*(T n*M n (pairs g))*n*(pairs g).length*T n + U n*(T n*P n (pairs g))^2 := by
    unfold epsilon
    rw [Nat.mul_add, Nat.mul_pow, Nat.pow_two (T n)]
    ac_rfl
  dsimp only
  rw [he]
  apply Nat.lt_of_mul_lt_mul_left (a := 4)
  refine Nat.lt_of_lt_of_eq (scaled_margins g).2 ?_
  rw [hL, Nat.pow_two]
  ac_rfl

def cSize := 2*1000 + (7*1000^7*1000 + 7*1000^7)

private theorem mass_power (s c : Nat) :
    7*s*(c*s^3)^7 = 7*c^7*s^22 := by
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_succ s 21]
  ac_rfl

theorem size_bound (g : Graph n) :
    let m := T n * total (points n (pairs g))
    let A := U n+2
    2*A + (m*A + m) ≤ cSize*(n+3)^26 := by
  have hs : 0 < n+3 := by omega
  have ha : U n + 2 ≤ 1000*(n+3)^4 := by
    refine Nat.le_trans (A_le n) ?_
    rw [L_eq]
    rw [Nat.pow_succ (n+3) 3]
    exact Nat.le_of_eq (by ac_rfl)
  have hm : T n * total (points n (pairs g)) ≤ 7*1000^7*(n+3)^22 := by
    calc
      _ ≤ _ := scaled_total g
      _ ≤ 7*(n+3)*(L n)^7 := by
        rw [scaled_M]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [L_eq]; exact mass_power (n+3) 1000
  have hma := Nat.mul_le_mul hm ha
  rw [Nat.mul_mul_mul_comm (7*1000^7), ← Nat.pow_add] at hma
  have ha' := Nat.le_trans ha (Nat.mul_le_mul_left 1000
    (Nat.pow_le_pow_right hs (show 4 ≤ 26 by decide)))
  have hm' := Nat.le_trans hm (Nat.mul_le_mul_left (7*1000^7)
    (Nat.pow_le_pow_right hs (show 22 ≤ 26 by decide)))
  unfold cSize
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 1000]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 ha') (Nat.add_le_add hma hm')

end Gamma.Reduction.Small
