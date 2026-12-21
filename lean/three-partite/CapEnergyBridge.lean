import CapEnergyPairs

/-!
The sparse port energy equals the unrestricted double sum over all
mobile jobs. The two directions of the reduction use the same identity.
-/

namespace Cap.Windows.Geo.Enumeration
open Gamma.CapEnergy Gamma.CapEnergy.Network
variable {m d n e R last : Nat} {W : Windows m d} {N : Network n e} {G : Geo W N R}
variable (E : G.Enumeration last)

theorem unary_charge {x : Fin m → Bool} {p : N.Bits} {z : Fin e → Bool}
    (hr : E.Reads x p z) :
    sum m (fun j => if x j then G.unary j else 0) =
    sum N.H (fun i => sum e (fun f => incidence (G.network.edge f) (N.row p i)) -
      reward (N.row p i)) := by
  change sum m (fun j => G.unaryTerm (G.tag x j)) = _
  rw [E.aggregate hr,G.long_zero,Int.add_zero]
  exact scongr fun i => G.unary_sum p i last

theorem pair_charge (h : G.L = 1) (hv : G.network.Valid)
    {x : Fin m → Bool} {p : N.Bits} {z : Fin e → Bool} (hr : E.Reads x p z) :
    sum m (fun i => sum m (W.pair x i)) =
    sum N.H (fun i => sum N.H (fun j =>
      G.network.pathCost (N.row p i) (N.row p j))) +
    sum N.H (fun i => sum e (G.fromLeft p z i)) +
    (sum N.H (fun i => sum e (G.toRight p z i)) + G.noise z) := by
  let F := fun q => sum m (fun j => G.interaction q (G.tag x j))
  have eq (i : Fin m) : sum m (W.pair x i) = F (G.tag x i) :=
    scongr fun j => G.pair_tag h x i j
  rw [scongr eq,E.aggregate hr]
  have expand (q : Tagged n e) :
      F q = sum N.H (fun i => block last (fun v t =>
        G.interaction q (sf (N:=N) p v t i))) +
      sum e (fun f => G.interaction q (lf z f)) := E.aggregate hr (G.interaction q)
  simp only [expand,badd,sadd]
  rw [short_short_sum E p]
  have front (i : Fin N.H) :
      block last (fun v t => sum e (fun f =>
        G.interaction (sf (N:=N) p v t i) (lf z f))) = sum e (G.fromLeft p z i) := by
    rw [bswap]
    exact scongr fun f => short_long_sum E hv p z i f
  rw [scongr front,sswap (fun f i =>
    block last (fun v t => G.interaction (lf z f) (sf (N:=N) p v t i)))]
  simp only [long_short_sum E hv p z]
  rfl

theorem energy_eq (h : G.L = 1) (hv : G.network.Valid)
    {x : Fin m → Bool} {p : N.Bits} {z : Fin e → Bool} (hr : E.Reads x p z) :
    W.energy G.unary x = G.network.energy p z := by
  rw [Windows.energy,sadd,E.unary_charge hr,E.pair_charge h hv hr]
  have hl (i : Fin N.H) :
      G.network.evenCost (N.row p i) z =
      (sum e (fun f => incidence (G.network.edge f) (N.row p i)) - reward (N.row p i)) +
      sum e (G.fromLeft p z i) := by
    unfold evenCost
    rw [sumPlus]
    unfold sum tot fromLeft
    simp only [network,row]
    omega
  change _ = sum N.H (fun i =>
    G.network.evenCost (N.row p i) z + sum e (G.toRight p z i) +
    sum N.H (fun j => G.network.pathCost (N.row p i) (N.row p j))) + G.noise z
  simp only [hl,sadd]
  omega

include E in
theorem threshold (h : G.L = 1) (hv : G.network.Valid) (k : Nat) :
    Gamma.IS.HasIS G.network.edges k ↔ ∃ x, W.energy G.unary x ≤ G.network.bound k := by
  rw [G.network.threshold hv]
  constructor
  · rintro ⟨p,z,hz⟩
    obtain ⟨x,hr⟩ := E.encode p z
    exact ⟨x,by rw [E.energy_eq h hv hr]; exact hz⟩
  · rintro ⟨x,hx⟩
    obtain ⟨p,z,hr⟩ := E.decode x
    exact ⟨p,z,by rw [← E.energy_eq h hv hr]; exact hx⟩

end Cap.Windows.Geo.Enumeration
