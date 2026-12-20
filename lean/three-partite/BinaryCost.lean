import BinaryProgram
import BitPolynomial
import DirectWords

/-!
# Binary cost of constructing the graph and the two scheduling instances

Model: a bit-cost RAM with a common word width. One tick for a word operation
is charged at the quadratic bit tariff in BinaryProgram. We charge the
matrix input and the entire output packet separately as well. A word store
can allocate at most one fresh word, so a consecutive address space needs
at most the initial cells plus the tick count. No counters for measuring
cost are evaluated by the algorithm. This is a cost semantics for the
specified program, not a statement about execution time in the Lean VM.
-/
namespace Gamma.Reduction.Binary
open Small.Direct

structure Input where
  order : List Bool
  target : List Bool
  cells : Array Bool

def Input.bits (x : Input) := x.order.length + x.target.length + x.cells.size

def source (n k : Nat) (a : Array Bool) : Input :=
  ⟨encode (n.log2+1) n, encode (n.log2+1) k, a⟩

theorem source_size (n k : Nat) (a : Array Bool) (ha : a.size = n*n) :
    n ≤ (source n k a).bits ∧ (source n k a).bits ≤ n*n + 2*(n+1) := by
  have := Nat.log2_le_self n
  have ns : n ≤ n*n := by
    cases n with
    | zero => decide
    | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  simp only [Input.bits, source, length_encode, ha]
  omega

def execute (x : Input) := run (decode x.order) (decode x.target) x.cells

theorem execute_source (n k : Nat) (a : Array Bool) (hk : k ≤ n) :
    execute (source n k a) = run n k a := by
  simp only [execute, source, decode_encode (Nat.lt_log2_self (n:=n)),
    decode_encode (Nat.lt_of_le_of_lt hk Nat.lt_log2_self)]

def volume (v w : Nat) := v*v + v*v + v*w + w+w+w

private theorem volume_mono {x y v w : Nat} (h : x ≤ y) (k : v ≤ w) :
    volume x v ≤ volume y w := by
  unfold volume
  repeat' first | assumption | apply Nat.add_le_add | apply Nat.mul_le_mul

def bitTime (w : Nat) (x : Input) :=
  let r := execute x
  (r.2 + x.bits + payload (pack w r.1) + 1) * tariff w

def budget (n w : Nat) :=
  (steps n + (n*n + 2*(n+1)) + volume (verticesCap n) w + 1) * tariff w

theorem bitTime_le (n k w : Nat) (a : Array Bool) (hk : k ≤ n) (ha : a.size = n*n) :
    bitTime w (source n k a) ≤ budget n w := by
  have hout : (execute (source n k a)).1 = expected (Small.reduction (Runtime.cells n a) k) := by
    rw [execute_source n k a hk, run_spec]
  have ht : (execute (source n k a)).2 ≤ steps n := by
    rw [execute_source n k a hk]
    exact steps_bound n k a
  have hp : payload (pack w (execute (source n k a)).1) ≤ volume (verticesCap n) w := by
    rw [hout, packet_size]
    exact volume_mono (Small.polynomial_bound _ _) (Nat.le_refl _)
  exact Nat.mul_le_mul_right (tariff w) (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add ht (source_size n k a ha).2) hp) 1)

theorem poly_vertices : Poly verticesCap := by
  unfold verticesCap
  exact (Poly.const _).mul ((Poly.id.add (Poly.const 3)).pow 26)

theorem poly_ops : Poly opBound := by
  unfold opBound
  simp only [compileCharge, Runtime.hCharge, Runtime.transferCharge, Runtime.pairCharge,
    Runtime.outputCharge, blocksCap]
  with_reducible repeat' first
    | exact poly_vertices | apply Poly.add | apply Poly.mul | apply Poly.pow
    | exact Poly.id | exact Poly.const _

theorem poly_steps : Poly steps := by
  unfold steps
  simp only [extra]
  with_reducible repeat' first
    | exact poly_ops | exact poly_vertices | apply Poly.add | apply Poly.mul | apply Poly.pow
    | exact Poly.id | exact Poly.const _

theorem poly_budget {f : Nat → Nat} (hf : Poly f) : Poly (fun n => budget n (f n)) := by
  simp only [budget, volume, tariff]
  with_reducible repeat' first
    | exact hf | exact poly_steps | exact poly_vertices | apply Poly.add | apply Poly.mul
    | apply Poly.pow | exact Poly.id | exact Poly.const _

end Gamma.Reduction.Binary
