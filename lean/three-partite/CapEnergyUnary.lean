import CapEnergyBlock
import CapCrossValid

namespace Cap.Windows.Geo
open Gamma.CapEnergy Gamma.CapEnergy.Network
variable {m d n e R last : Nat} {W : Windows m d} {N : Network n e} (G : Geo W N R)

def origin (v : Fin n) (a : Int) (q : Label n e) : Int := if q = .inl (v,0) then a else 0

def credit : Label n e → Int
  | .inl (_,t) => if t = 0 then 1 else 0
  | .inr _ => 0

def adjustment (q : Label n e) : Int :=
  sum e (fun f =>
    origin (N.edge f).u (G.fee f) q + origin (N.edge f).v (G.fee f) q) - credit q

def unary (j : Fin m) := G.adjustment (G.job j)

theorem unary_eq (hR : 3 ≤ R) (hv : G.network.Valid) (i j : Fin m)
    (h : W.a i = W.a j) : G.unary i = G.unary j := by
  rw [unary, unary, G.job_of_a_eq hR hv i j h]

def unaryTerm (q : Tagged n e) := if q.2 then G.adjustment q.1 else 0

theorem long_zero (z : Fin e → Bool) : sum e (fun f => G.unaryTerm (lf z f)) = 0 := by
  simp [unaryTerm,lf,adjustment,credit,origin,sconst]

theorem reward_sum (x : Row n) : sum n (fun v => if x v 0 then 1 else 0) = reward x := by
  unfold reward sum tot
  induction List.finRange n with
  | nil => simp
  | cons a l ih => cases h : x a 0 <;> simp [h,ih,Int.add_comm]

theorem origin_sum (x : Row n) (v : Fin n) (a : Int) :
    sum n (fun w => if x w 0 then origin (e:=e) v a (.inl (w,0)) else 0) =
    if x v 0 then a else 0 := by
  rw [ssingle v]
  · simp [origin]
  · intro w hw; simp [origin, hw]

theorem unary_sum (p : N.Bits) (i : Fin N.H) (last : Nat) :
    block last (fun v t => G.unaryTerm (sf (N:=N) p v t i)) =
    sum e (fun f => incidence (G.network.edge f) (N.row p i)) - reward (N.row p i) := by
  let x := N.row p i
  have h (v : Fin n) :
      tot (List.range (last+1)) (fun t => G.unaryTerm (sf (N:=N) p v t i)) =
      sum e (fun f =>
        (if x v 0 then origin (e:=e) (N.edge f).u (G.fee f) (.inl (v,0)) else 0) +
        (if x v 0 then origin (e:=e) (N.edge f).v (G.fee f) (.inl (v,0)) else 0)) -
      (if x v 0 then 1 else 0) := by
    rw [tsingle _ List.nodup_range 0 (by simp)]
    · cases hv : p v 0 i <;> simp [x,row,unaryTerm,sf,adjustment,credit,hv,sconst]
    · intro b _ hb; simp [unaryTerm,sf,adjustment,credit,origin,hb,sconst]
  unfold block
  rw [scongr h, ssub, reward_sum, sswap]
  congr 1
  apply scongr
  intro f
  rw [sadd,origin_sum,origin_sum]
  simp [network,incidence,Port.toEdge,x]

end Cap.Windows.Geo
