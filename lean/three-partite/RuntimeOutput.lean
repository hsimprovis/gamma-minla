import Size

/-!
# Emitting the full adjacency matrix

Unit of account: a word load or store, a tag test, an integer comparison,
addition, truncated subtraction, multiplication, or branch costs one.
Fixed-size constructors use a constant number of word stores. Each tick
charge below is a conservative bound on these operations. Blocks are a
linked list of triples. The returned matrix is a list of rows in index
order. The threshold is a separate output word.

This module takes a *computed* compressed instance. The construction of
that instance is a separate calculation.
-/
namespace Gamma.Reduction.Runtime

def readMiddle : List Block → Nat → Vertex × Nat
  | [], _ => (.middle 0 0, 4)
  | b :: bs, i =>
    if i < b.count then (.middle b.q b.j, 8)
    else let (v,t) := readMiddle bs (i-b.count); (v,t+8)

theorem readMiddle_spec (bs : List Block) (i : Nat) :
    (readMiddle bs i).1 = findMiddle bs i ∧
    (readMiddle bs i).2 ≤ 8*bs.length+4 := by
  induction bs generalizing i with
  | nil => simp [readMiddle,findMiddle]
  | cons b bs ih =>
    rw [readMiddle,findMiddle]
    split
    · simp [List.length_cons]; omega
    · obtain ⟨hv,ht⟩ := ih (i-b.count)
      simp [hv]; omega

def readVertex (I : Instance) (i : Nat) : Vertex × Nat :=
  if i < I.A then (.source (i+1),6)
  else if i < 2*I.A then (.sink (i-I.A+1),9)
  else let (v,t) := readMiddle I.middles (i-2*I.A); (v,t+9)

theorem readVertex_cost (I : Instance) (i : Nat) :
    (readVertex I i).2 ≤ 8*I.middles.length+13 := by
  unfold readVertex
  split <;> (try split) <;> simp only
  all_goals first | omega | have := (readMiddle_spec I.middles (i-2*I.A)).2; omega

theorem readVertex_val (I : Instance) (i : Fin I.size) :
    (readVertex I i.val).1 = I.vertex i := by
  simp only [readVertex,Instance.vertex]
  split <;> (try split) <;> first | rfl | exact (readMiddle_spec _ _).1

/-- Runs over a preexisting list, paying for each load, increment and output
list cell. The callback returns its own charged operations. -/
def walk (f : α → β × Nat) : List α → List β × Nat
  | [] => ([],2)
  | x :: xs =>
    let (y,ct) := f x
    let (ys,cts) := walk f xs
    (y::ys,ct+cts+7)

theorem walk_val (f : α → β × Nat) (xs : List α) :
    (walk f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs <;> simp_all [walk]

theorem walk_cost' (f : α → β × Nat) (xs : List α) (b : Nat)
    (h : ∀ x ∈ xs, (f x).2 ≤ b) : (walk f xs).2 ≤ xs.length*(b+7)+2 := by
  induction xs with
  | nil => simp [walk]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [walk,List.length_cons,Nat.succ_mul]
    omega

/-- Build the integers 0,...,n−1 by one downward loop with a cons accumulator. -/
def indices : Nat → List Nat → List Nat × Nat
  | 0, acc => (acc,2)
  | n+1, acc => let (l,t) := indices n (n::acc); (l,t+6)

theorem indices_spec (n : Nat) (acc : List Nat) :
    indices n acc = (List.range n ++ acc,6*n+2) := by
  induction n generalizing acc with
  | zero => simp [indices]
  | succ n ih => simp [indices,List.range_succ,ih]; omega

def sumCounts : List Block → Nat × Nat
  | [] => (0,2)
  | b :: bs => let (n,t) := sumCounts bs; (b.count+n,t+6)

theorem sumCounts_spec (bs : List Block) :
    sumCounts bs = (total bs,6*bs.length+2) := by
  induction bs <;> simp_all [sumCounts,total] <;> omega

/-- The two tag dispatches, comparison and boolean output have bounded
cost even in the worst case. Graph queries do not invoke a hidden oracle. -/
def bitCell (u v : Vertex) : Bool × Nat := (joins u v,8)

def emit (I : Instance) : (List (List Bool) × Nat) × Nat :=
  let (m,t₀) := sumCounts I.middles
  let (is,t₁) := indices (2*I.A+m) []
  let (vs,t₂) := walk (readVertex I) is
  let (rows,t₃) := walk (fun u => walk (bitCell u) vs) vs
  ((rows,I.threshold),t₀+t₁+t₂+t₃+8)

theorem finRange_vals (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp [Fin.cast]

theorem emit_output (I : Instance) :
    (emit I).1 = ((List.finRange I.size).map (fun u => (List.finRange I.size).map (I.graph u)),
      I.threshold) := by
  unfold emit
  simp only [sumCounts_spec,indices_spec,List.append_nil,walk_val]
  change _ = (_,I.threshold)
  rw [show 2*I.A+total I.middles=I.size from rfl,← finRange_vals I.size]
  simp only [List.map_map, Function.comp_def, readVertex_val, bitCell]
  rfl

def outputCharge (N b : Nat) := 6*b+2 + (6*N+2) + (N*(8*b+20)+2) +
    (N*(15*N+9)+2) + 8

theorem emit_cost (I : Instance) : (emit I).2 ≤ outputCharge I.size I.middles.length := by
  let n := I.size
  let b := I.middles.length
  let vs := (walk (readVertex I) (List.range n)).1
  have hv := walk_cost' (readVertex I) (List.range n) (8*b+13) (fun i _ => readVertex_cost I i)
  simp only [List.length_range] at hv
  have hl : vs.length = n := by simp [vs,walk_val]
  have hr (v : Vertex) : (walk (bitCell v) vs).2 ≤ 15*n+2 := by
    have hh := walk_cost' (bitCell v) vs 8 (fun _ _ => Nat.le_refl _)
    simpa [hl,Nat.mul_comm] using hh
  have ht := walk_cost' (fun u => walk (bitCell u) vs) vs (15*n+2) (fun u _ => hr u)
  rw [hl] at ht
  unfold emit
  simp only [sumCounts_spec,indices_spec,List.append_nil]
  change 6*b+2+(6*n+2)+(walk (readVertex I) (List.range n)).2 +
    (walk (fun u => walk (bitCell u) vs) vs).2 + 8 ≤ outputCharge n b
  unfold outputCharge
  simp only [Nat.add_assoc] at hv ht
  change _ ≤ n*(8*b+20)+2 at hv
  change _ ≤ n*(15*n+9)+2 at ht
  omega

end Gamma.Reduction.Runtime
