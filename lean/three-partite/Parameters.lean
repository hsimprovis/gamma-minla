import Size

/-! # Magnitudes of the geometric reduction parameters -/

namespace Gamma.Reduction.Size

variable {n : Nat}

def quarter (n : Nat) := 250 * (n+1)^4

theorem dividers (n : Nat) : L n = 4 * quarter n ∧ half n = 2 * quarter n := by
  unfold L half quarter
  omega

private theorem margins (u p n : Nat) :
    let m := 100*(u+1)*(p+1)^2*(n+1)
    u*p^2 < m ∧ 6*n*u*p < m := by
  let t := (u+1)*(p+1)^2*(n+1)
  have hm : 100*(u+1)*(p+1)^2*(n+1) = 100*t := by simp [t, Nat.mul_assoc]
  have hp : 0 < (p+1)^2 := Nat.pow_pos (by omega)
  have ht : 0 < t := Nat.mul_pos (Nat.mul_pos (by omega) hp) (by omega)
  have hu : u ≤ u+1 := by omega
  have hpp : p^2 ≤ (p+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have hpt : p ≤ (p+1)^2 := by
    have hx := Nat.pow_le_pow_right (show 0 < p+1 by omega) (show 1 ≤ 2 by decide)
    simp only [Nat.pow_one] at hx
    omega
  have hi : u*p^2 ≤ t := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul hu hpp)
      (show 1 ≤ n+1 by omega)
  have hj : u*p*n ≤ t := Nat.mul_le_mul (Nat.mul_le_mul hu hpt) (by omega)
  have hr : 6*n*u*p = 6*(u*p*n) := by ac_rfl
  rw [hm, hr]
  omega

theorem core_dominance (n : Nat) (E : Edges) :
    let m := M n E
    6*n*m*U n*P n E + U n*(P n E)^2 < 2*m^2 := by
  let m := M n E
  obtain ⟨ha,hc⟩ := margins (U n) (P n E) n
  change U n*(P n E)^2 < m at ha
  change 6*n*U n*P n E < m at hc
  have hm : 0 < m := by omega
  have hx := Nat.mul_le_mul_right m (Nat.le_of_lt hc)
  have hy := Nat.mul_le_mul_right m (show 1 ≤ m by omega)
  have hr : 6*n*m*U n*P n E = 6*n*U n*P n E*m := by ac_rfl
  change 6*n*m*U n*P n E + U n*(P n E)^2 < 2*m^2
  rw [hr, Nat.pow_two m]
  omega

def epsilon (n : Nat) (E : Edges) := 60*M n E*n*E.length + U n*(P n E)^2

theorem error_gap (g : Graph n) : epsilon n (pairs g) < M n (pairs g) * quarter n := by
  let E := pairs g
  let m := M n E
  have ha : U n*(P n E)^2 < m := (margins (U n) (P n E) n).1
  have he := Nat.mul_le_mul_left n (edge_bound g)
  have hx : n*(n*n) ≤ (n+1)^4 := by
    calc
      _ = n^3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (n+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hz : 0 < (n+1)^4 := Nat.pow_pos (by omega)
  have hy : 60*(n*E.length)+1 ≤ quarter n := by
    unfold quarter
    change n*E.length ≤ n*(n*n) at he
    omega
  have ht := Nat.mul_le_mul_left m hy
  have hr : m*(60*(n*E.length)+1) = 60*m*n*E.length+m := by
    rw [Nat.mul_add, Nat.mul_one]
    ac_rfl
  rw [hr] at ht
  change 60*m*n*E.length + U n*(P n E)^2 < m * quarter n
  omega

def base (n : Nat) (E : Edges) :=
  3*M n E*(H n E + L n*(E.map (fun (i,j) => choose2 (j-i))).sum)

theorem threshold_nonnegative (g : Graph n) (k : Nat) (hk : k ≤ n) :
    k * (M n (pairs g) * L n / 2) ≤ base n (pairs g) := by
  let E := pairs g
  let m := M n E
  have hh : half n * n ≤ H n E := by
    change half n * n ≤ H n (pairs g)
    rw [H_eq]
    omega
  have ht : m * L n / 2 = m * half n := by
    have hr : m * L n = (m * half n)*2 := by rw [L_half]; ac_rfl
    rw [hr]
    omega
  change k * (m * L n / 2) ≤ base n E
  rw [ht]
  calc
    _ = m * (half n * k) := by ac_rfl
    _ ≤ m * H n E := Nat.mul_le_mul_left m (Nat.le_trans (Nat.mul_le_mul_left _ hk) hh)
    _ ≤ base n E := Nat.mul_le_mul (show m ≤ 3*m by omega) (Nat.le_add_right _ _)

end Gamma.Reduction.Size
