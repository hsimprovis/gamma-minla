import Std

/-! Two finite tests of a direct MinLA reduction on the four-cycle.
    Run with Lean 4.24.0. Positions start at zero, which preserves distances. -/

namespace FourCycleAdaptation

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Edge := Nat × Nat
def vertices : List Nat := [0, 1, 2, 3]
def square : List Edge := [(0,1), (1,2), (2,3), (0,3)]
def triangleWithLeaf : List Edge := [(0,1), (1,2), (2,3), (1,3)]
def diamond : List Edge := [(0,1), (0,3), (1,2), (3,2), (0,2)]

def permutationsOfLength : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, unused => unused.flatMap fun v =>
      (permutationsOfLength k (unused.erase v)).map (v :: ·)

def orders := permutationsOfLength 4 vertices

def cost (edges : List Edge) (order : List Nat) : Nat :=
  (edges.map fun (u,v) =>
    let x := order.idxOf u
    let y := order.idxOf v
    max x y - min x y).sum

def forward (edges : List Edge) (order : List Nat) : Bool :=
  edges.all fun (u,v) => order.idxOf u < order.idxOf v

def outNeighbors (edges : List Edge) (u : Nat) : List Nat :=
  vertices.filter fun v => edges.contains (u,v)

def nested (edges : List Edge) : Bool :=
  vertices.all fun u => vertices.all fun v =>
    let a := outNeighbors edges u
    let b := outNeighbors edges v
    a.all b.contains || b.all a.contains

theorem allOrders : orders.length = 24 ∧ orders.Nodup ∧
    (∀ p ∈ orders, p.length = 4 ∧ p.Nodup ∧ ∀ v ∈ p, v ∈ vertices) := by
  decide +kernel

theorem squareCosts :
    (orders.filter (fun p => cost square p == 6)).length = 16 ∧
    (orders.filter (fun p => cost square p == 8)).length = 8 := by
  decide +kernel

theorem squareLower : ∀ p ∈ orders, 6 ≤ cost square p := by decide +kernel

theorem diamondLayouts : nested diamond = true ∧
    orders.filter (forward diamond) = [[0,1,3,2], [0,3,1,2]] := by
  decide +kernel

theorem diamondRecovery : ∀ p ∈ orders, forward diamond p = true →
    cost diamond p = 9 ∧ cost square p = 6 := by decide +kernel

theorem diamondThreshold (t : Nat) :
    (∃ p ∈ orders, cost square p ≤ t) ↔
    (∃ p ∈ orders, forward diamond p = true ∧ cost diamond p ≤ t + 3) := by
  constructor
  · rintro ⟨p, hp, hcost⟩
    have hmin := squareLower p hp
    refine ⟨[0,1,3,2], by decide +kernel, by decide +kernel, ?_⟩
    change 9 ≤ t + 3
    omega
  · rintro ⟨p, hp, hf, hcost⟩
    obtain ⟨htarget, hsource⟩ := diamondRecovery p hp hf
    exact ⟨p, hp, by omega⟩

/-- The smallest prefix in the fixed order 0,1,2,3 containing both endpoints. -/
def edgePrefixes (edges : List Edge) : List (List Nat) :=
  edges.map fun (u,v) => List.range (max u v + 1)

theorem prefixCollision :
    edgePrefixes square = edgePrefixes triangleWithLeaf ∧
    (∀ p ∈ orders, 5 < cost square p) ∧
    [0,1,2,3] ∈ orders ∧ cost triangleWithLeaf [0,1,2,3] = 5 := by
  decide +kernel

end FourCycleAdaptation
