import Gamma

/-!
# The uniform polynomial-time optimization question

The machine is deterministic and has one two-way infinite tape. A single
finite table is shared across input sizes. Each transition reads one symbol,
writes one symbol, and moves by at most one cell. There is no state or table
indexed by the input graph and no oracle for a step count.

The input is n ones, a marker, the adjacency matrix in row-major order, and
a marker. Its length is n² + n + 2. At halt the head must point to the
start of the output. For each vertex in arrangement order, write an n-bit
row with just that vertex's bit set. A marker terminates the output.
Scratch symbols outside the output are immaterial.
-/

namespace Gamma
namespace TM

inductive Letter where
  | zero | one | mark | blank
  deriving DecidableEq, Repr

def bit (b : Bool) : Letter := if b then .one else .zero

inductive Move where
  | left | stay | right
  deriving DecidableEq, Repr

structure Action (states : Nat) where
  next : Fin states
  write : Letter
  move : Move

/-- Missing entries mean halt. The domain has just four entries per state. -/
structure Machine where
  states : Nat
  start : Fin states
  table : Fin states → Letter → Option (Action states)

/-- The nearest tape cell is at the head of each list. The right list
includes the cell under the head. Trailing implicit cells are blank. -/
structure Config (states : Nat) where
  state : Fin states
  left : List Letter
  right : List Letter

def advance (s : Config k) (a : Action k) : Config k :=
  match a.move with
  | .left => ⟨a.next, s.left.drop 1, s.left.headD .blank :: a.write :: s.right.drop 1⟩
  | .stay => ⟨a.next, s.left, a.write :: s.right.drop 1⟩
  | .right => ⟨a.next, a.write :: s.left, s.right.drop 1⟩

def transition (M : Machine) (s : Config M.states) : Option (Action M.states) :=
  M.table s.state (s.right.headD .blank)

/-- Returns a configuration only if the machine halts in at most k moves. -/
def run (M : Machine) : Nat → Config M.states → Option (Config M.states)
  | 0, s => if (transition M s).isNone then some s else none
  | k+1, s =>
    match transition M s with
    | none => some s
    | some a => run M k (advance s a)

def input {n : Nat} (g : Graph n) : List Letter :=
  List.replicate n .one ++ [.mark] ++
  ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => bit (g u v)) ++
  [.mark]

def output {n : Nat} (p : Order n) : List Letter :=
  (p.flatMap fun u => (List.finRange n).map fun v => bit (u == v)) ++ [.mark]

private theorem cells_length {n : Nat} (f : Fin n → Fin n → Letter) (p : Order n) :
    (p.flatMap fun u => (List.finRange n).map (f u)).length = p.length * n := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem input_length {n : Nat} (g : Graph n) : (input g).length = n * n + n + 2 := by
  simp only [input, List.length_append, List.length_singleton, List.length_replicate,
    cells_length, List.length_finRange]
  omega

theorem output_length {n : Nat} {g : Graph n} {p : Order n} (hp : Feasible g p) :
    (output p).length = n * n + 1 := by
  simp only [output, List.length_append, List.length_singleton, cells_length,
    hp.1.length_eq, List.length_finRange]

private theorem bit_inj {x y : Bool} (h : bit x = bit y) : x = y := by
  cases x <;> cases y <;> simp_all [bit]

theorem input_inj {n : Nat} {g h : Graph n} (he : input g = input h) : g = h := by
  let row (k : Graph n) (u : Fin n) := (List.finRange n).map (fun v => bit (k u v))
  have aux : ∀ (p : Order n), p.flatMap (row g) = p.flatMap (row h) →
      ∀ u ∈ p, ∀ v, g u v = h u v := by
    intro p
    induction p with
    | nil => simp
    | cons x p ih =>
      intro hflat u hu v
      rw [List.flatMap_cons, List.flatMap_cons] at hflat
      obtain ⟨hx, ht⟩ := List.append_inj hflat (by simp [row])
      rcases List.mem_cons.mp hu with he | hm
      · subst u
        exact bit_inj (List.map_eq_map_iff.mp hx v (mem_vertices v))
      · exact ih ht u hm v
  have hm := List.append_cancel_left (List.append_cancel_right he)
  funext u v
  exact aux _ hm u (mem_vertices u) v

theorem output_inj {n : Nat} {p q : Order n} (hl : p.length = q.length)
    (he : output p = output q) : p = q := by
  let row (u : Fin n) := (List.finRange n).map (fun v => bit (u == v))
  have aux : ∀ (p q : Order n), p.length = q.length →
      p.flatMap row = q.flatMap row → p = q := by
    intro p
    induction p with
    | nil =>
      intro q hlen _
      cases q <;> simp_all
    | cons x p ih =>
      intro q hlen hflat
      cases q with
      | nil => simp at hlen
      | cons y q =>
        rw [List.flatMap_cons, List.flatMap_cons] at hflat
        obtain ⟨hxy, ht⟩ := List.append_inj hflat (by simp [row])
        have hx := bit_inj (List.map_eq_map_iff.mp hxy y (mem_vertices y))
        have heq : x = y := by simpa using hx
        have htail := ih q (Nat.succ.inj hlen) ht
        rw [heq, htail]
  exact aux p q hl (List.append_cancel_right he)

def solvesWithin {n : Nat} (M : Machine) (k : Nat) (g : Graph n) : Prop :=
  ∃ (s : Config M.states) (p : Order n),
    run M k ⟨M.start, [], input g⟩ = some s ∧
    s.right.take (n * n + 1) = output p ∧ Optimal g p

end TM

/-- The machine and constants are chosen before the graph size. -/
def PolynomialMinLA (family : (n : Nat) → Graph n → Prop) : Prop :=
  ∃ (M : TM.Machine) (c d : Nat), ∀ (n : Nat) (g : Graph n),
    family n g → TM.solvesWithin M (c * (n + 1)^d) g

def GeneralPolynomial : Prop :=
  PolynomialMinLA (fun _ g => IsGamma g)

def HeightThreePolynomial : Prop :=
  PolynomialMinLA (fun _ g => IsGamma g ∧ HeightLE3 g)

def TwoSourcePolynomial : Prop :=
  PolynomialMinLA (fun _ g => ∃ a b, TwoSource g a b)

theorem general_implies_heightThree : GeneralPolynomial → HeightThreePolynomial := by
  rintro ⟨M, c, d, h⟩
  exact ⟨M, c, d, fun n g hg => h n g hg.1⟩

theorem heightThree_implies_twoSource : HeightThreePolynomial → TwoSourcePolynomial := by
  rintro ⟨M, c, d, h⟩
  refine ⟨M, c, d, ?_⟩
  rintro n g ⟨a, b, hab⟩
  exact h n g ⟨hab.1, hab.2.1⟩

end Gamma
