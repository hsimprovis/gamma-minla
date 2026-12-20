import MachineCore

/-! Deterministic execution with an explicit stack. Each call dispatches one
instruction and each return consumes one frame, or halts on an empty stack.
The pass frame accounts for returning from a tail call. -/
namespace Gamma.Reduction.Machine

inductive Frame where
  | pass
  | pairLeft (g : Code) (x : Tree)
  | pairRight (y : Tree)
  | comp (f : Code)
  | branch (yes no : Code) (x : Tree)
  | fold (body : Code) (a b z : Tree)
  | iterFirst (body : Code) (a b : Tree)
  | iterSecond (body : Code) (a : Tree)
  deriving Repr

inductive State where
  | call (p : Code) (x : Tree) (k : List Frame)
  | ret (y : Tree) (k : List Frame)
  | done (y : Tree)
  deriving Repr

def step : State → State
  | .call .id x k => .ret x k
  | .call .nil _ k => .ret .nil k
  | .call .left x k => .ret x.left k
  | .call .right x k => .ret x.right k
  | .call (.pair f g) x k => .call f x (.pairLeft g x :: k)
  | .call (.comp f g) x k => .call g x (.comp f :: k)
  | .call (.branch p f g) x k => .call p x (.branch f g x :: k)
  | .call (.fold f g) x k =>
    match x.left with
    | .nil => .call f x.right (.pass :: k)
    | .node a b => .call (.fold f g) (.node b x.right) (.fold g a b x.right :: k)
  | .call (.iter f) x k =>
    match x.left with
    | .nil => .ret x.right k
    | .node a b => .call (.iter f) (.node b x.right) (.iterFirst f a b :: k)
  | .ret y (.pass :: k) => .ret y k
  | .ret y (.pairLeft g x :: k) => .call g x (.pairRight y :: k)
  | .ret z (.pairRight y :: k) => .ret (.node y z) k
  | .ret y (.comp f :: k) => .call f y (.pass :: k)
  | .ret y (.branch f g x :: k) =>
    match y with
    | .nil => .call g x (.pass :: k)
    | .node _ _ => .call f x (.pass :: k)
  | .ret y (.fold g a b z :: k) => .call g (.node a (.node b (.node y z))) (.pass :: k)
  | .ret y (.iterFirst f a b :: k) => .call (.iter f) (.node b y) (.iterSecond f a :: k)
  | .ret y (.iterSecond _ .nil :: k) => .ret y k
  | .ret y (.iterSecond f (.node _ _) :: k) => .call f y (.pass :: k)
  | .ret y [] => .done y
  | .done y => .done y

def run : Nat → State → State
  | 0, s => s
  | n+1, s => run n (step s)

theorem run_add (m n : Nat) (s : State) : run (m+n) s = run n (run m s) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add, run, ih]; rfl

@[simp] theorem run_done (n : Nat) (y : Tree) : run n (.done y) = .done y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, step, ih]

private def Executes (p : Code) (x : Tree) (r : Tree × Nat) : Prop :=
  ∀ k, run (2*r.2-1) (.call p x k) = .ret r.1 k

private theorem Executes.full {p : Code} {x : Tree} {r : Tree × Nat} (h : Executes p x r)
    (k : List Frame) : run (2*r.2) (.call p x k) = step (.ret r.1 k) := by
  have e := h k
  cases hc : 2*r.2 with
  | zero => rw [hc] at e; contradiction
  | succ n =>
    rw [hc, Nat.add_sub_cancel] at e
    rw [run_add, e]
    rfl

private theorem twice1 (a : Nat) : 2*(a+1)-1 = 2*a+1 := by omega
private theorem twice2 (a b : Nat) : 2*(a+b+1)-1 = 2*a+2*b+1 := by omega
private theorem twice3 (a b c : Nat) : 2*(a+b+c+1)-1 = 2*a+2*b+2*c+1 := by omega

private theorem executes_fold (f g : Code)
    (hf : ∀ x, Executes f x (f.eval x)) (hg : ∀ x, Executes g x (g.eval x)) (x : Tree) :
    Executes (.fold f g) x (foldRun f.eval g.eval x.left x.right) := by
  generalize hx : x.left = c
  induction c generalizing x with
  | nil =>
    intro k
    simp only [foldRun]
    rw [twice1, run, step, hx]
    dsimp only
    rw [(hf _).full]
    rfl
  | node a b _ ih =>
    intro k
    simp only [foldRun]
    rw [twice2, run, step, hx]
    dsimp only
    have tail : Executes (.fold f g) (.node b x.right) (foldRun f.eval g.eval b x.right) :=
      ih _ rfl
    rw [run_add, tail.full, step, (hg _).full]
    rfl

private theorem executes_iter (f : Code) (hf : ∀ x, Executes f x (f.eval x)) (x : Tree) :
    Executes (.iter f) x (iterRun f.eval x.left x.right) := by
  generalize hx : x.left = c
  induction c generalizing x with
  | nil =>
    intro k
    simp only [iterRun]
    rw [show 2*1-1 = 0+1 by rfl, run, step, hx]
    rfl
  | node a b _ ih =>
    intro k
    have tail (z : Tree) : Executes (.iter f) (.node b z) (iterRun f.eval b z) := ih _ rfl
    cases a with
    | nil =>
      simp only [iterRun]
      rw [twice2, run, step, hx]
      dsimp only
      rw [run_add, (tail _).full, step, (tail _).full]
      rfl
    | node u v =>
      simp only [iterRun]
      rw [twice3, run, step, hx]
      dsimp only
      rw [run_add, run_add, (tail _).full, step, (tail _).full, step, (hf _).full]
      rfl

private theorem executes_eval (p : Code) (x : Tree) : Executes p x (p.eval x) := by
  induction p generalizing x with
  | id | nil | left | right => intro k; rfl
  | pair f g hf hg =>
    intro k
    simp only [Code.eval]
    rw [twice2, run, step, run_add, (hf _).full, step, (hg _).full]
    rfl
  | comp f g hf hg =>
    intro k
    simp only [Code.eval]
    rw [twice2, run, step, run_add, (hg _).full, step, (hf _).full]
    rfl
  | branch p f g hp hf hg =>
    intro k
    simp only [Code.eval]
    cases e : (p.eval x).1 with
    | nil =>
      dsimp only
      rw [twice2, run, step, run_add, (hp _).full, e, step, (hg _).full]
      rfl
    | node a b =>
      dsimp only
      rw [twice2, run, step, run_add, (hp _).full, e, step, (hf _).full]
      rfl
  | fold f g hf hg => exact executes_fold f g hf hg x
  | iter f hf => exact executes_iter f hf x

theorem steps_return (p : Code) (x : Tree) (k : List Frame) :
    run (2 * (p.eval x).2 - 1) (.call p x k) = .ret (p.eval x).1 k :=
  executes_eval p x k

theorem steps_eval (p : Code) (x : Tree) :
    run (2 * (p.eval x).2) (.call p x []) = .done (p.eval x).1 :=
  (executes_eval p x).full []

theorem steps_eval_of_le (p : Code) (x : Tree) {n : Nat} (h : 2 * (p.eval x).2 ≤ n) :
    run n (.call p x []) = .done (p.eval x).1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add, steps_eval, run_done]

/-- The first halt is at twice the dispatch count, and the output is unique. -/
theorem steps_eval_iff (p : Code) (x y : Tree) (n : Nat) :
    run n (.call p x []) = .done y ↔ 2 * (p.eval x).2 ≤ n ∧ (p.eval x).1 = y := by
  constructor
  · intro halt
    have enough : 2 * (p.eval x).2 ≤ n := by
      apply Nat.le_of_not_lt
      intro h
      have before : n ≤ 2 * (p.eval x).2 - 1 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le before
      have ret := steps_return p x []
      rw [hm, run_add, halt, run_done] at ret
      contradiction
    rw [steps_eval_of_le p x enough] at halt
    exact ⟨enough, State.done.inj halt⟩
  · rintro ⟨enough, rfl⟩
    exact steps_eval_of_le p x enough

end Gamma.Reduction.Machine
