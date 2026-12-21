import Independent

/-!
Binary energy for the two-page construction. The indices of the short
jobs run from 0 to `last v` inclusive. A contact at t joins t to t+1.
The order of copy indices in a contact is always (even, odd).
-/
namespace Gamma.CapEnergy

structure Port (n : Nat) where
  u : Fin n
  v : Fin n
  i : Nat
  j : Nat
  a : Nat
  b : Nat

variable {n e : Nat}

def Port.toEdge (f : Port n) : IS.Edge n := ⟨f.u, f.v, min f.a f.b⟩

structure Network (n e : Nat) where
  edge : Fin e → Port n
  last : Fin n → Nat
  contact : Fin n → Nat → Nat
  noise : (Fin e → Bool) → Int
  D : Nat

abbrev Row (n : Nat) := Fin n → Nat → Bool

def charge (c : Nat) (a b : Bool) : Int := if a = b then c else 0
def chosen (s : List (Fin n)) (v : Fin n) : Bool := decide (v ∈ s)
def alternator (x : Bool) (t : Nat) : Bool := if t % 2 = 0 then x else !x

namespace Network
variable (N : Network n e)

def H : Nat := 8 * N.D * (n + e + 1)^2
def U : Nat := 2 * N.D * e^2
def edges : List (IS.Edge n) := (List.finRange e).map fun f => (N.edge f).toEdge
def baseSum : Int := (N.edges.map fun f => (f.w : Int)).sum
def B : Int := N.H * N.baseSum
def bound (k : Nat) : Int := N.B - N.H * (k : Int) + (N.H : Int) / 2

structure Valid : Prop where
  pos : 1 ≤ N.D
  even : ∀ f, (N.edge f).i % 2 = 0
  odd : ∀ f, (N.edge f).j % 2 = 1
  left : ∀ f, (N.edge f).i ≤ N.last (N.edge f).u
  right : ∀ f, (N.edge f).j ≤ N.last (N.edge f).v
  coeff : ∀ f, 1 ≤ (N.edge f).a ∧ (N.edge f).a ≤ 2*N.D ∧
               1 ≤ (N.edge f).b ∧ (N.edge f).b ≤ 2*N.D
  adj : ∀ v t, t < N.last v → 1 ≤ N.contact v t
  small : ∀ z, 0 ≤ N.noise z ∧ N.noise z ≤ N.U

abbrev Bits := Fin n → Nat → Fin N.H → Bool

def row (p : N.Bits) (i : Fin N.H) : Row n := fun v t => p v t i

/-- Split the origin unary cost into a reward and two incidence charges.
Summing the latter over incident edges gives exactly λ + 1. -/
def reward (x : Row n) : Int :=
  (((List.finRange n).filter fun v => x v 0).length : Int)

def incidence (f : Port n) (x : Row n) : Int :=
  (if x f.u 0 then (f.toEdge.w : Int) else 0) +
  (if x f.v 0 then (f.toEdge.w : Int) else 0)

def evenCost (x : Row n) (z : Fin e → Bool) : Int :=
  ((List.finRange e).map fun t =>
    let f := N.edge t
    incidence f x + charge f.a (x f.u f.i) (z t)).sum - reward x

def oddCost (y : Row n) (z : Fin e → Bool) : Int :=
  ((List.finRange e).map fun t =>
    let f := N.edge t
    charge f.b (y f.v f.j) (z t)).sum

def link (x y : Row n) (v : Fin n) (t : Nat) : Int :=
  if t % 2 = 0 then charge (N.contact v t) (x v t) (y v (t+1))
  else charge (N.contact v t) (y v t) (x v (t+1))

def pathCost (x y : Row n) : Int :=
  ((List.finRange n).map fun v =>
    ((List.range (N.last v)).map (N.link x y v)).sum).sum

/-- Interactions of every pair of copies across each consecutive contact.
Each long-port charge and each unary term occurs once per short copy. -/
def energy (p : N.Bits) (z : Fin e → Bool) : Int :=
  ((List.finRange N.H).map fun i =>
    N.evenCost (N.row p i) z + N.oddCost (N.row p i) z +
    ((List.finRange N.H).map fun j => N.pathCost (N.row p i) (N.row p j)).sum).sum +
    N.noise z

def pairCost (x y : Row n) (z : Fin e → Bool) : Int :=
  N.evenCost x z + N.oddCost y z + N.H * N.pathCost x y

end Network
end Gamma.CapEnergy
