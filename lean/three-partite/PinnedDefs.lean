import LayoutCut

namespace Gamma.Reduction.Layout
open Transfer
local notation "T" => Transfer.total

def NearSite (t : Nat) (x : Point) : Prop :=
  t ≤ x.q ∧ x.q ≤ t+65 ∧ t ≤ x.j ∧ x.j ≤ t+65

def Pinned (I : Instance) (K W : Nat) (site : Point → Option Nat) : Prop :=
  ∀ i ∈ others I K, ∀ t, site (pt I i) = some t → NearSite t (pt I i) ∧
    ∃ x y : Point, NearSite t x ∧ NearSite t y ∧ inversion x y ∧
      W ≤ T (fun j => if pt I j = x then 1 else 0) (others I K) ∧
      W ≤ T (fun j => if pt I j = y then 1 else 0) (others I K)

def singleBase (A : Nat) (site : Point → Option Nat) (x : Point) :=
  match site x with
  | none => 0
  | some t => (A*t + 2*t*(A-t) + t*t) - 1024*A

def singleErr (A : Nat) (site : Point → Option Nat) (x : Point) :=
  match site x with
  | none => 5*A^2
  | some _ => 2048*A

def pinBase (I : Instance) (K : Nat) (site : Point → Option Nat) :=
  T (fun i => singleBase I.A site (pt I i)) (others I K)

def pinErr (I : Instance) (K : Nat) (site : Point → Option Nat) :=
  T (fun i => singleErr I.A site (pt I i)) (others I K)

end Gamma.Reduction.Layout
