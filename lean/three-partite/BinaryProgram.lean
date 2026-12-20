import DirectRuntime
import ScheduleOutput
import BinaryCodec

/-!
# Joint output of the three decision reductions

The input has two unsigned binary headers and a row-major Boolean array.
The packet contains the two adjacency matrices and all variable numerical
fields. Fixed unit processing times or unit weights are implicit. Word
boundaries are part of the format. Cost counters are observations only.
-/
namespace Gamma.Reduction.Binary
open Small.Direct Runtime Schedule

def run (n k : Nat) (a : Array Bool) : Outputs × Nat :=
  let ((rs,c),t) := reduceAndEmit n k a
  let (out,u) := convert rs c
  (out, t + u + 4)

theorem run_spec (n k : Nat) (a : Array Bool) :
    let I := Small.reduction (cells n a) k
    run n k a = (expected I, (reduceAndEmit n k a).2 + extra I.size + 4) := by
  unfold run
  simp only [reduceAndEmit_val]
  change ((convert (matrix _) _).1, _ + (convert (matrix _) _).2 + 4) = _
  rw [convert_matrix]

def steps (n : Nat) := opBound n + extra (verticesCap n) + 4

private theorem extra_mono {x y : Nat} (h : x ≤ y) : extra x ≤ extra y := by
  unfold extra
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem steps_bound (n k : Nat) (a : Array Bool) : (run n k a).2 ≤ steps n := by
  rw [run_spec]
  have h : (Small.reduction (cells n a) k).size ≤ verticesCap n :=
    Small.polynomial_bound _ _
  exact Nat.add_le_add_right (Nat.add_le_add (reduction_operations n k a) (extra_mono h)) 4

structure Packet where
  size : List Bool
  forward : Rows
  reverse : Rows
  data : List (List Bool)
  arrangement : List Bool
  schedule : List Bool

def pack (w : Nat) (o : Outputs) : Packet :=
  ⟨encode w o.size,o.forward,o.reverse,o.data.map (encode w),
   encode w o.arrangement,encode w o.schedule⟩

def unpack (p : Packet) : Outputs :=
  ⟨decode p.size,p.forward,p.reverse,p.data.map decode,
   decode p.arrangement,decode p.schedule⟩

theorem unpack_expected (I : Instance) (w : Nat) (h : IsGamma I.graph)
    (hs : I.size < 2^w) (hv : 2*I.size ≤ 2^w)
    (hc : I.threshold < 2^w) (hb : bound I < 2^w) :
    unpack (pack w (expected I)) = expected I := by
  have hd : ∀ v, decode (encode w (load I.graph v)) = load I.graph v := by
    intro v
    have := load_bounds h.1 v
    exact decode_encode (by omega)
  simp only [unpack, pack, expected, decode_encode hs, decode_encode hc,
    decode_encode hb, List.map_map, Function.comp_def, hd]

def payload (p : Packet) :=
  (p.forward.map List.length).sum + (p.reverse.map List.length).sum +
  (p.data.map List.length).sum + p.size.length + p.arrangement.length + p.schedule.length

private theorem sum_const (l : List α) (n : Nat) :
    (l.map (fun _ => n)).sum = l.length * n := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem packet_size (I : Instance) (w : Nat) :
    payload (pack w (expected I)) = I.size*I.size + I.size*I.size + I.size*w + w+w+w := by
  simp only [payload, pack, expected, matrix, List.map_map, Function.comp_def,
    List.length_map, List.length_finRange, length_encode, sum_const]

/-- One bit-column charge per full-adder row position. The common quadratic
tariff also covers word copies, comparisons, shifts, branches and addressing. -/
def tariff (w : Nat) := 3*(w+1)^2

theorem arithmetic (w x y : Nat) (hx : x < 2^w) (hy : y < 2^w) :
    let a := encode w x
    let b := encode w y
    decode (add a b false).1 = x+y ∧ (add a b false).2 ≤ tariff w ∧
    decode (mul a b).1 = x*y ∧ (mul a b).2 ≤ tariff w := by
  dsimp only
  rw [decode_add, decode_mul, decode_encode hx, decode_encode hy, add_cost,
      length_encode, length_encode, Nat.max_self]
  refine ⟨rfl, ?_, rfl, mul_cost (by simp) (by simp)⟩
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (w+1)
  unfold tariff
  omega

end Gamma.Reduction.Binary
