import MachineSteps

/-! A bit-serial interface for the tree machine. A leaf is false and a
binary constructor is true, in postfix order. The input list has a known
end. Each transition reads or writes at most one bit. -/
namespace Gamma.Reduction.Machine

/-- Specification of the wire format. Only the specification uses append. -/
def Tree.wire : Tree → List Bool
  | .nil => [false]
  | .node a b => a.wire ++ b.wire ++ [true]

@[simp] theorem Tree.wire_length (x : Tree) : x.wire.length = x.size := by
  induction x with
  | nil => rfl
  | node a b ha hb => simp [Tree.wire, Tree.size, ha, hb, Nat.add_assoc]

inductive WireState where
  | read (p : Code) (bits : List Bool) (stack : List Tree)
  | compute (s : State)
  | write (pending : List Tree) (out : List Bool)
  | done (out : List Bool)
  | invalid
  deriving Repr

/-- Reading a constructor combines the top two stack entries. Writing
visits the right subtree first, prepending bits into their final order. -/
def wireStep : WireState → WireState
  | .read p (false :: bits) stack => .read p bits (.nil :: stack)
  | .read p (true :: bits) (b :: a :: stack) => .read p bits (.node a b :: stack)
  | .read p [] [x] => .compute (.call p x [])
  | .read _ _ _ => .invalid
  | .compute (.done y) => .write [y] []
  | .compute s => .compute (step s)
  | .write (.nil :: pending) out => .write pending (false :: out)
  | .write (.node a b :: pending) out => .write (b :: a :: pending) (true :: out)
  | .write [] out => .done out
  | .done out => .done out
  | .invalid => .invalid

def wireRun : Nat → WireState → WireState
  | 0, s => s
  | n+1, s => wireRun n (wireStep s)

theorem wireRun_add (m n : Nat) (s : WireState) :
    wireRun (m+n) s = wireRun n (wireRun m s) := by
  induction m generalizing s with
  | zero => simp [wireRun]
  | succ m ih => rw [Nat.succ_add, wireRun, ih]; rfl

@[simp] theorem wireRun_done (n : Nat) (out : List Bool) :
    wireRun n (.done out) = .done out := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wireRun, wireStep, ih]

theorem wireRun_read (p : Code) (x : Tree) (bits : List Bool) (stack : List Tree) :
    wireRun x.size (.read p (x.wire ++ bits) stack) = .read p bits (x :: stack) := by
  induction x generalizing bits stack with
  | nil => rfl
  | node a b ha hb =>
    rw [Tree.size, Tree.wire, List.append_assoc, List.append_assoc,
        wireRun_add, wireRun_add, ha, hb]
    rfl

theorem Tree.wire_injective : Function.Injective Tree.wire := by
  intro x y h
  have same : x.size = y.size := by rw [← wire_length, h, wire_length]
  have read := wireRun_read .id x [] []
  rw [same, h, wireRun_read] at read
  exact (List.cons.inj (WireState.read.inj read).2.2).1.symm

theorem wireRun_write (y : Tree) (pending : List Tree) (out : List Bool) :
    wireRun y.size (.write (y :: pending) out) = .write pending (y.wire ++ out) := by
  induction y generalizing pending out with
  | nil => rfl
  | node a b ha hb =>
    rw [Tree.size, Tree.wire, wireRun, wireStep, Nat.add_comm, wireRun_add, hb, ha,
        List.append_assoc, List.append_assoc]
    rfl

private theorem compute_step (s : State) (h : ∀ y, s ≠ .done y) :
    wireStep (.compute s) = .compute (step s) := by
  cases s with
  | call | ret => rfl
  | done y => exact (h y rfl).elim

theorem wireRun_compute (p : Code) (x : Tree) (n : Nat) (h : n ≤ 2 * (p.eval x).2) :
    wireRun n (.compute (.call p x [])) = .compute (run n (.call p x [])) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have active : ∀ y, run n (.call p x []) ≠ .done y := by
      intro y done
      exact Nat.not_le_of_gt h ((steps_eval_iff p x y n).mp done).1
    rw [wireRun_add, ih (Nat.le_of_succ_le h), run_add, wireRun, compute_step _ active]
    rfl

/-- Besides one step per input and output bit and two per instruction,
three transitions enter computation, enter serialization, and halt. -/
def wireCost (p : Code) (x : Tree) : Nat :=
  x.size + 2 * (p.eval x).2 + (p.eval x).1.size + 3

theorem wire_steps_write (p : Code) (x : Tree) :
    wireRun (wireCost p x - 1) (.read p x.wire []) = .write [] (p.eval x).1.wire := by
  have read := wireRun_read p x [] []
  rw [List.append_nil] at read
  rw [show wireCost p x - 1 = x.size + 1 + 2 * (p.eval x).2 + 1 + (p.eval x).1.size by
        unfold wireCost; omega,
      wireRun_add, wireRun_add, wireRun_add, wireRun_add, read]
  change wireRun (p.eval x).1.size
    (wireRun 1 (wireRun (2 * (p.eval x).2) (.compute (.call p x [])))) = _
  rw [wireRun_compute p x _ (Nat.le_refl _), steps_eval]
  change wireRun (p.eval x).1.size (.write [(p.eval x).1] []) = _
  rw [wireRun_write, List.append_nil]

theorem wire_steps_eval (p : Code) (x : Tree) :
    wireRun (wireCost p x) (.read p x.wire []) = .done (p.eval x).1.wire := by
  rw [show wireCost p x = wireCost p x - 1 + 1 by unfold wireCost; omega,
      wireRun_add, wire_steps_write]
  rfl

theorem wire_steps_eval_of_le (p : Code) (x : Tree) {n : Nat} (h : wireCost p x ≤ n) :
    wireRun n (.read p x.wire []) = .done (p.eval x).1.wire := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wireRun_add, wire_steps_eval, wireRun_done]

theorem wire_steps_eval_iff (p : Code) (x : Tree) (bits : List Bool) (n : Nat) :
    wireRun n (.read p x.wire []) = .done bits ↔
      wireCost p x ≤ n ∧ (p.eval x).1.wire = bits := by
  constructor
  · intro halt
    have enough : wireCost p x ≤ n := by
      apply Nat.le_of_not_lt
      intro h
      have before : n ≤ wireCost p x - 1 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le before
      have ready := wire_steps_write p x
      rw [hm, wireRun_add, halt, wireRun_done] at ready
      contradiction
    rw [wire_steps_eval_of_le p x enough] at halt
    exact ⟨enough, WireState.done.inj halt⟩
  · rintro ⟨enough, rfl⟩
    exact wire_steps_eval_of_le p x enough

end Gamma.Reduction.Machine
