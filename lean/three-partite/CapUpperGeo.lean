import CapBase
import CapEnergyDefs

namespace Cap.Windows
open Gamma.CapEnergy
variable {m d n e : Nat}

/-- Port positions within a vertex block. -/
def PortAt (N : Network n e) (w : Fin n) (t : Nat) (f : Fin e) :=
  ((N.edge f).u = w ∧ (N.edge f).i = t) ∨ ((N.edge f).v = w ∧ (N.edge f).j = t)

/-- Geometry in units of four slots. L is the guard block size.
A job is either a short at a vertex and local index, or an edge. -/
structure Geo (W : Windows m d) (N : Network n e) (R : Nat) where
  L : Nat
  pos : 0 < L
  base : Fin n → Nat
  page : Fin e → Bool
  job : Fin m → Sum (Fin n × Nat) (Fin e)
  blocks : ∀ v w, v < w → base v + N.last v + 2 ≤ base w
  short : ∀ i v t, job i = .inl (v,t) → t ≤ N.last v ∧
    W.a i = (4*(base v+t)+1)*L ∧ W.b i = (4*(base v+t)+7)*L
  long : ∀ i f, job i = .inr f →
    W.a i = (4*(base (N.edge f).u+(N.edge f).i)+4)*L ∧
    W.b i = (4*(base (N.edge f).v+(N.edge f).j)+4)*L
  spaced : ∀ w t s f g, PortAt N w t f → PortAt N w s g → f ≠ g →
    t + R ≤ s ∨ s + R ≤ t
  forward : ∀ f, (N.edge f).u < (N.edge f).v
  pages : ∀ f g, (N.edge f).u < (N.edge g).u →
    (N.edge g).u < (N.edge f).v → (N.edge f).v < (N.edge g).v → page f ≠ page g
  starts : ∀ f g, (N.edge f).u = (N.edge g).u → (N.edge f).i < (N.edge g).i →
    (N.edge g).v < (N.edge f).v
  ends : ∀ f g, (N.edge f).v = (N.edge g).v → (N.edge f).j < (N.edge g).j →
    (N.edge g).u < (N.edge f).u
  sides : ∀ f g, (N.edge f).v = (N.edge g).u → (N.edge f).j < (N.edge g).i

end Cap.Windows
