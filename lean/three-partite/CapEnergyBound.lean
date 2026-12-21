import CapEnergyUnary
namespace Cap.Windows.Geo
open Gamma.CapEnergy
variable {m d n e R : Nat} {W : Windows m d} {N : Network n e} (G : Geo W N R)

theorem unary_bound (h : G.network.Valid) (i : Fin m) :
    -1 ≤ G.unary i ∧ G.unary i ≤ 4*(N.D:Int)*e := by
  let F := fun f =>
    origin (N.edge f).u (G.fee f) (G.job i) + origin (N.edge f).v (G.fee f) (G.job i)
  have hf (f : Fin e) : 0 ≤ F f ∧ F f ≤ 4*(N.D:Int) := by
    have hc : G.fee f ≤ 2*N.D := (h.coeff f).2.1
    unfold F origin
    split <;> split <;> omega
  have hl := smono (f:=fun _ => 0) (g:=F) (fun f => (hf f).1)
  have hu := smono (f:=F) (g:=fun _ => 4*(N.D:Int)) (fun f => (hf f).2)
  rw [sconst,Int.mul_zero] at hl
  rw [sconst,Int.mul_comm] at hu
  have hcr : 0 ≤ credit (G.job i) ∧ credit (G.job i) ≤ 1 := by
    rcases G.job i with ⟨v,t⟩ | f
    · unfold credit; split <;> omega
    · simp [credit]
  change -1 ≤ sum e F - credit (G.job i) ∧ sum e F - credit (G.job i) ≤ _
  omega
end Cap.Windows.Geo
