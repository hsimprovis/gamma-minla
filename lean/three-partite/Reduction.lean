import Gamma

/-!
# Explicit decision reduction

The decision equivalence is stated here as `Correct` and proved as
`Gamma.Reduction.correct` in the module `Complete`.
Use run-length encoding for the middle vertices so that individual arcs
and the threshold can be computed without expanding the enormous graph.
-/

namespace Gamma.Reduction

inductive Vertex where
  | source (i : Nat)
  | middle (q j : Nat)
  | sink (i : Nat)
  deriving Repr, DecidableEq

def joins : Vertex → Vertex → Bool
  | .source _, .sink _ => true
  | .source i, .middle q _ => decide (i ≤ q)
  | .middle _ j, .sink i => decide (i ≤ j)
  | _, _ => false

def fromVertices (v : Fin n → Vertex) : Graph n := fun a b => joins (v a) (v b)

def rank : Vertex → Nat
  | .source _ => 0
  | .middle _ _ => 1
  | .sink _ => 2

theorem rank_le (v : Vertex) : rank v ≤ 2 := by cases v <;> simp [rank]

theorem rank_lt {v u : Vertex} (h : joins v u = true) : rank v < rank u := by
  cases v <;> cases u <;> simp_all [rank, joins]

theorem height (v : Fin n → Vertex) : HeightLE3 (fromVertices v) := by
  intro a b c d h₁ h₂ h₃
  have := rank_lt h₁
  have := rank_lt h₂
  have := rank_lt h₃
  have := rank_le (v d)
  omega

private abbrev Included (v u : Vertex) : Prop :=
  ∀ z, joins v z = true → joins u z = true

private theorem ordered (v u : Vertex) : Included v u ∨ Included u v := by
  cases v <;> cases u
  case source.source i j =>
    rcases Nat.le_total j i with h | h
    · left; intro z; cases z <;> simp [joins] <;> omega
    · right; intro z; cases z <;> simp [joins] <;> omega
  case middle.middle p i q j =>
    rcases Nat.le_total i j with h | h
    · left; intro z; cases z <;> simp [joins] <;> omega
    · right; intro z; cases z <;> simp [joins] <;> omega
  all_goals first
    | solve | left; intro z; cases z <;> simp [joins]
    | right; intro z; cases z <;> simp [joins]

theorem gamma (v : Fin n → Vertex) : IsGamma (fromVertices v) := by
  refine ⟨fun a h => Nat.lt_irrefl _ (rank_lt h), fun a b => ?_⟩
  rcases ordered (v a) (v b) with h | h
  · exact Or.inl (fun z => h (v z))
  · exact Or.inr (fun z => h (v z))

structure Block where
  q : Nat
  j : Nat
  count : Nat
  deriving Repr

abbrev Edges := List (Nat × Nat)
def pairs (g : Graph n) : Edges :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter (fun v => u.val < v.val && g u v)).map fun v =>
      (u.val, v.val)

def choose2 (n : Nat) := n * (n - 1) / 2
def total (bs : List Block) := (bs.map Block.count).sum
def common (b c : Block) := min b.q c.q + min b.j c.j

def pairConstant : List Block → Nat
  | [] => 0
  | b :: bs =>
    choose2 b.count * common b b +
    (bs.map (fun c => b.count * c.count * common b c)).sum + pairConstant bs

structure Instance where
  A : Nat
  middles : List Block
  threshold : Nat
  deriving Repr

def Instance.size (g : Instance) := 2 * g.A + total g.middles

def findMiddle : List Block → Nat → Vertex
  | [], _ => .middle 0 0
  | b :: bs, i =>
    if i < b.count then .middle b.q b.j else findMiddle bs (i - b.count)

def Instance.vertex (g : Instance) (u : Fin g.size) : Vertex :=
  if u.val < g.A then .source (u.val + 1)
  else if u.val < 2 * g.A then .sink (u.val - g.A + 1)
  else findMiddle g.middles (u.val - 2 * g.A)

def Instance.graph (g : Instance) : Graph g.size := fromVertices g.vertex

def transfer (A b : Nat) (bs : List Block) : Instance :=
  let D := 5 * total bs * A^2 + 1
  let m := D * total bs
  let K := m * A
  let allBlocks := ⟨A, A, K⟩ :: bs.map (fun p => {p with count := D * p.count})
  let arcs := A^2 + (allBlocks.map (fun c => (c.q + c.j) * c.count)).sum
  let C := arcs + (A^3 - A^2) + K * (2 * A^2 - A) + pairConstant allBlocks
  ⟨A, allBlocks, C + D^2 * b + 5 * m * A^2⟩

def reduceEdges (n k : Nat) (E : Edges) : Instance :=
  let L := 1000 * (n + 1)^4
  let U := (n + 2) * L
  let h := fun i => L / 2 + L * (E.map (fun (a,j) => if a = i then j-i else 0)).sum
  let H := ((List.range n).map h).sum
  let P := H + E.length
  let M := 100 * (U+1) * (P+1)^2 * (n+1)
  let node := fun x y count => Block.mk (x+1) (U+1-y) count
  let cores := (List.range n).flatMap fun i =>
    let add := fun x y => node (i*L + x) ((n-i)*L + y)
    [add 2 6 M, add 4 10 (2*M), add 6 2 (2*M), add 8 8 M, add 5 0 (h i)]
  let probes := E.map fun (i,j) => node (j*L + 5) ((n-i)*L + 4) 1
  let C₀ := 3*M*(H + L*(E.map (fun (i,j) => choose2 (j-i))).sum)
  let b := C₀ + M*L/4 - k*(M*L/2)
  transfer (U+2) b (cores ++ probes)

def reduction (g : Graph n) (k : Nat) : Instance := reduceEdges n k (pairs g)

theorem reduction_family (g : Graph n) (k : Nat) :
    IsGamma (reduction g k).graph ∧ HeightLE3 (reduction g k).graph :=
  ⟨gamma _, height _⟩

/-- Read the strict upper triangle as an undirected simple graph. -/
def independentYes (g : Graph n) (k : Nat) : Prop :=
  ∃ s : List (Fin n), s.Nodup ∧ k ≤ s.length ∧
    ∀ u ∈ s, ∀ v ∈ s, u.val < v.val → g u v = false

def decisionYes (i : Instance) : Prop :=
  ∃ p, Feasible i.graph p ∧ cost i.graph p ≤ i.threshold

/-- The reduction equivalence proved in the module `Complete`. -/
def Correct : Prop :=
  ∀ (n k : Nat) (g : Graph n), 0 < n → k ≤ n →
    (independentYes g k ↔ decisionYes (reduction g k))

end Gamma.Reduction
