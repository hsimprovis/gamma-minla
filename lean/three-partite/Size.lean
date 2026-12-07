import ReducedQ

/-! # Polynomial bound on the number of vertices after expansion -/

namespace Gamma.Reduction.Size

variable {n : Nat}

private theorem map_val (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Fin.cast]

private theorem sum_bound {α : Type} (l : List α) (f : α → Nat) (a : Nat)
    (h : ∀ x ∈ l, f x ≤ a) : (l.map f).sum ≤ l.length * a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (List.mem_cons.mpr (.inr hy)))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem edge_bound (g : Graph n) : (pairs g).length ≤ n * n := by
  unfold pairs
  rw [List.length_flatMap]
  conv => rhs; lhs; rw [← List.length_finRange (n:=n)]
  apply sum_bound
  intro x _
  simpa using List.length_filter_le (fun (v : Fin n) => x.val < v.val && g x v)
    (List.finRange n)

def half (n : Nat) := 500 * (n+1)^4
def L (n : Nat) := 1000 * (n+1)^4
def U (n : Nat) := (n+2) * L n
def h (n : Nat) (E : Edges) (i : Nat) :=
  L n / 2 + L n * (E.map (fun (a,j) => if a = i then j-i else 0)).sum
def H (n : Nat) (E : Edges) := ((List.range n).map (h n E)).sum
def P (n : Nat) (E : Edges) := H n E + E.length
def M (n : Nat) (E : Edges) := 100 * (U n+1) * (P n E+1)^2 * (n+1)

theorem L_half (n : Nat) : L n = 2 * half n := by unfold L half; omega

theorem H_eq (g : Graph n) :
    H n (pairs g) = half n * n + L n * ((weighted g).map IS.Edge.w).sum := by
  unfold H
  rw [← map_val n, List.map_map]
  have hc : h n (pairs g) ∘ Fin.val = copies (weighted g) (half n) := by
    funext v
    rw [copies_pairs, ← L_half]
    unfold Function.comp h
    dsimp only
    congr 3
    apply List.map_congr_left
    rintro ⟨i,j⟩ _
    by_cases hv : i = v.val <;> simp [hv]
  rw [hc, copies_sum _ _ _ (nodup_vertices n), List.length_finRange, ← L_half]
  simp [frontWeight]

theorem weights_bound (g : Graph n) :
    ((weighted g).map IS.Edge.w).sum ≤ (n*n)*n := by
  have he : (weighted g).length ≤ n*n := by
    simpa [← weighted_pairs g] using edge_bound g
  apply Nat.le_trans _ (Nat.mul_le_mul_right n he)
  apply sum_bound
  intro e he
  have hw := ((weighted_spec g e).mp he).2.2
  have hv := e.v.isLt
  omega

def shape (A t : Nat) : Nat :=
  let m := (5*t*A^2 + 1)*t
  2*A + (m*A + m)

private theorem scale_total (D : Nat) (bs : List Block) :
    total (bs.map (fun p => {p with count := D*p.count})) = D * total bs := by
  induction bs with
  | nil => simp [total]
  | cons b bs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [ih]

theorem transfer_size (A b : Nat) (bs : List Block) :
    (transfer A b bs).size = shape A (total bs) := by
  let D := 5 * total bs * A^2 + 1
  change 2*A + total (⟨A, A, (D * total bs) * A⟩ ::
    bs.map (fun p => {p with count := D*p.count})) = _
  have h : ∀ b bs, total (b :: bs) = b.count + total bs := by simp [total]
  rw [h, scale_total]
  rfl

private theorem total_append (p q : List Block) : total (p ++ q) = total p + total q := by
  simp [total]

def node (n x y count : Nat) : Block := ⟨x+1, U n+1-y, count⟩
def core (n : Nat) (E : Edges) (i : Nat) : List Block :=
  let add := fun x y => node n (i*L n+x) ((n-i)*L n+y)
  [add 2 6 (M n E), add 4 10 (2*M n E), add 6 2 (2*M n E), add 8 8 (M n E),
   add 5 0 (h n E i)]
def probe (n : Nat) : Nat × Nat → Block :=
  fun (i,j) => node n (j*L n+5) ((n-i)*L n+4) 1

private theorem core_size (n : Nat) (E : Edges) (xs : List Nat) :
    total (xs.flatMap (core n E)) = xs.length * (6*M n E) + (xs.map (h n E)).sum := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have ht : total (core n E x) = 6*M n E + h n E x := by
      simp [total, core, node]
      omega
    simp only [List.flatMap_cons, total_append, ih, ht, List.length_cons, Nat.succ_mul,
      List.map_cons, List.sum_cons]
    omega

private theorem probe_size (n : Nat) (E : Edges) :
    total (E.map (probe n)) = E.length := by
  induction E with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    cases x
    simp [probe, node, Nat.add_comm]

theorem size_eq (g : Graph n) (k : Nat) :
    (reduction g k).size = shape (U n + 2) (n * (6 * M n (pairs g)) + P n (pairs g)) := by
  unfold reduction reduceEdges
  dsimp only
  rw [transfer_size]
  change shape (U n + 2) (total (((List.range n).flatMap (core n (pairs g))) ++
    (pairs g).map (probe n))) = _
  rw [total_append, core_size, probe_size, List.length_range, Nat.add_assoc]
  rfl

private def Bound (n x c d : Nat) := x ≤ c * (n+1)^d

private theorem fixed (n c : Nat) : Bound n c c 0 := by simp [Bound]

private theorem plus {x y a b i j : Nat} (hx : Bound n x a i) (hy : Bound n y b j) :
    Bound n (x+y) (a+b) (max i j) := by
  unfold Bound at *
  have h₁ := Nat.pow_le_pow_right (Nat.zero_lt_succ n) (Nat.le_max_left i j)
  have h₂ := Nat.pow_le_pow_right (Nat.zero_lt_succ n) (Nat.le_max_right i j)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans hx (Nat.mul_le_mul_left a h₁))
    (Nat.le_trans hy (Nat.mul_le_mul_left b h₂))

private theorem times {x y a b i j : Nat} (hx : Bound n x a i) (hy : Bound n y b j) :
    Bound n (x*y) (a*b) (i+j) := by
  unfold Bound at *
  rw [Nat.pow_add]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul hx hy

private theorem squared {x a i : Nat} (h : Bound n x a i) :
    Bound n (x^2) (a*a) (i+i) := by
  simpa only [Nat.pow_two] using times h h

def cM := 100*(2000+1)*((1501+1)*(1501+1))*1
def cT := 1*(6*cM)+1501
def cD := 5*cT*(2002*2002)+1
def cSize := 2*2002 + (cD*cT*2002 + cD*cT)

/-- A single constant works for all graph sizes and all thresholds. -/
theorem polynomial_bound (g : Graph n) (k : Nat) :
    (reduction g k).size ≤ cSize * (n+1)^57 := by
  have hn : Bound n n 1 1 := by simp [Bound]
  have hn₁ : Bound n (n+1) 1 1 := by simp [Bound]
  have hn₂ : Bound n (n+2) 2 1 := by simp [Bound]; omega
  have hL : Bound n (L n) 1000 4 := Nat.le_refl _
  have hlf : Bound n (half n) 500 4 := Nat.le_refl _
  have hU : Bound n (U n) 2000 5 := times hn₂ hL
  have hA : Bound n (U n+2) 2002 5 := plus hU (fixed n 2)
  have hE : Bound n (pairs g).length 1 2 := Nat.le_trans (edge_bound g) (times hn hn)
  have hW : Bound n ((weighted g).map IS.Edge.w).sum 1 3 :=
    Nat.le_trans (weights_bound g) (times (times hn hn) hn)
  have hH : Bound n (H n (pairs g)) 1500 7 := by
    rw [H_eq]
    exact plus (times hlf hn) (times hL hW)
  have hP : Bound n (P n (pairs g)) 1501 7 := plus hH hE
  have hM := times (times (times (fixed n 100) (plus hU (fixed n 1)))
    (squared (plus hP (fixed n 1)))) hn₁
  change Bound n (M n (pairs g)) cM 20 at hM
  let T := n * (6 * M n (pairs g)) + P n (pairs g)
  have hT := plus (times hn (times (fixed n 6) hM)) hP
  change Bound n T cT 21 at hT
  have hD := plus (times (times (fixed n 5) hT) (squared hA)) (fixed n 1)
  change Bound n (5*T*(U n+2)^2+1) cD 31 at hD
  have hm := times hD hT
  rw [size_eq]
  have hf := plus (times (fixed n 2) hA) (plus (times hm hA) hm)
  change Bound n (shape (U n+2) T) cSize 57 at hf
  exact hf

end Gamma.Reduction.Size
