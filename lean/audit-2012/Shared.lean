import Std

namespace Audit2012

inductive Node (n t m : Nat) where
  | sink (i : Fin n)
  | leaf (i : Fin n) (k : Fin t)
  | edge (e : Fin m)
  deriving DecidableEq, Repr

abbrev sumF {n : Nat} (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

def rawCost {n t m : Nat} (lo hi : Fin m → Fin n) (p : Node n t m → Nat) : Nat :=
  (sumF fun i => sumF fun k => p (.sink i) - p (.leaf i k)) +
  sumF fun e => (p (.sink (lo e)) - p (.edge e)) + (p (.sink (hi e)) - p (.edge e))

def span {n m : Nat} (lo hi : Fin m → Fin n) : Nat :=
  sumF fun e => (hi e).val - (lo e).val

def tri (t : Nat) := t*(t+1)/2

structure Valid {n t m : Nat} (lo hi : Fin m → Fin n) (p : Node n t m → Nat) : Prop where
  inj : ∀ {u v}, p u = p v → u = v
  leaf_lt : ∀ i k, p (.leaf i k) < p (.sink i)
  edge_lo : ∀ e, p (.edge e) < p (.sink (lo e))
  edge_hi : ∀ e, p (.edge e) < p (.sink (hi e))

end Audit2012
