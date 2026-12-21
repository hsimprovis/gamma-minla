import CapLayoutBounds
import CapEnergyBound

namespace Cap.Layout.Source
variable {n e R : Nat} (P : Source n e R)

theorem unaryBound (i : Fin P.m) :
    (P.G.unary i).natAbs ≤ unaryPoly (n+e+R+1) := by
  have ub := P.G.unary_bound P.valid i
  have nonneg : 0 ≤ 4*(P.N.D : Int)*e := Int.mul_nonneg
    (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have small : (P.G.unary i).natAbs ≤ 4*P.N.D*e + 1 := by
    rw [← Int.ofNat_le, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]
    omega
  exact Nat.le_trans small (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 P.spanBound) (by omega)) 1)

theorem scaleBound :
    P.W.scale P.G.unary ≤ scalePoly (mobilePoly (n+e+R+1))
      (spanPoly (n+e+R+1)) (unaryPoly (n+e+R+1)) :=
  Nat.le_trans (P.W.scaleUpper _ P.unaryBound) (scaleMono P.mobileBound P.spanBound (Nat.le_refl _))

/-- Total number of jobs after scaling, with the block size determined
by all pair and unary corrections. -/
theorem jobBound :
    P.m + P.D * P.W.scale P.G.unary ≤ jobPoly (n+e+R+1) :=
  Nat.add_le_add P.mobileBound (Nat.mul_le_mul P.spanBound P.scaleBound)

end Cap.Layout.Source
