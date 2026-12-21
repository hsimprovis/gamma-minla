import SpacedSource
import SmallComplete

/-! The size parameter before subdivision is the vertex plus edge count.
On the NP-hard family with at most twice as many edges as vertices it is linear. -/
namespace Gamma.Reduction.Spaced
variable {n : Nat}

def reduce (g : Graph n) (k : Nat) := Small.reduction (graph g) (target g k)

/-- Omitted cells of the original adjacency matrix create no extra blocks.
The expansion has sixteen special copies for every ordinary occurrence. -/
theorem size_exact (g : Graph n) (k : Nat) :
    let bs := Small.points (N g) (pairs (graph g))
    let m := Small.T (N g) * total bs
    (reduce g k).size = 2*(2*(Small.U (N g)+2)) + 17*m := by
  dsimp only
  unfold reduce Small.reduction Instance.size
  rw [Small.total_actual]
  simp only [Small.transfer]
  omega

theorem size_sensitive (g : Graph n) (k : Nat) :
    (reduce g k).size ≤ Small.cSize*(1+5*(n+(pairs g).length))^5 :=
  Small.size_bound (graph g) (target g k)

theorem size_lower (g : Graph n) (k : Nat) :
    (n+(pairs g).length)^5 ≤ (reduce g k).size := by
  let d := N g
  have hd : n+(pairs g).length ≤ d := by unfold d N s; omega
  apply Nat.le_trans (Nat.pow_le_pow_left hd 5)
  unfold reduce Small.reduction Instance.size
  rw [Small.total_actual, Small.total_points]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  have ht : d ≤ Small.T d := by unfold Small.T; omega
  have hm : d^3 ≤ 6 * Small.M d (pairs (graph g)) := by
    have h := Nat.pow_le_pow_left (show d ≤ 1+d by omega) 3
    unfold Small.M
    omega
  rw [Nat.pow_succ d 4, Nat.mul_comm, Nat.pow_succ d 3, Nat.mul_comm (d^3)]
  exact Nat.mul_le_mul ht (Nat.le_trans (Nat.mul_le_mul_left d hm) (Nat.le_add_right _ _))

theorem sparse_bound (g : Graph n) (k : Nat) (h : (pairs g).length ≤ 2*n) :
    (reduce g k).size ≤ Small.cSize*15^5*(1+n)^5 := by
  apply Nat.le_trans (size_sensitive g k)
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)

theorem dense_bound (g : Graph n) (k : Nat) :
    (reduce g k).size ≤ Small.cSize*5^5*(1+n)^10 := by
  apply Nat.le_trans (size_sensitive g k)
  rw [show (1+n)^10 = ((1+n)^2)^5 by rw [← Nat.pow_mul],
    Nat.mul_assoc, ← Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := Size.edge_bound g
  rw [Nat.pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add n,Nat.mul_one]
  omega

end Gamma.Reduction.Spaced
