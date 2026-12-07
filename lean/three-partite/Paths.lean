import Gamma

/-!
# From vertex arrangements to paths of subsets

The certificate checker works on bit masks. These lemmas connect those
states and cut costs to the permutation and arc-length specifications.
-/

namespace Gamma

variable {n : Nat}

theorem step_bit (m : Nat) (v : Fin n) (i : Nat) :
    (step m v).testBit i = true ↔ m.testBit i = true ∨ v.val = i := by
  simp [step, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem mask_bit (p : Order n) (i : Nat) :
    (mask p).testBit i = true ↔ ∃ v ∈ p, v.val = i := by
  have aux : ∀ m, (p.foldl step m).testBit i = true ↔
      m.testBit i = true ∨ ∃ v ∈ p, v.val = i := by
    induction p with
    | nil => simp
    | cons v p ih => simp [List.foldl_cons, ih, step_bit, or_assoc]
  simp [mask, aux]

theorem mask_mem (p : Order n) (v : Fin n) :
    (mask p).testBit v.val = true ↔ v ∈ p := by
  rw [mask_bit]
  exact ⟨fun ⟨_, hm, he⟩ => (Fin.ext he) ▸ hm, fun hm => ⟨v, hm, rfl⟩⟩

theorem mask_step (pre : Order n) (v : Fin n) :
    mask (pre ++ [v]) = step (mask pre) v := by simp [mask]

theorem mask_perm {p q : Order n} (hp : p.Perm q) : mask p = mask q := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [mask_bit, hp.mem_iff]

theorem mask_and {p q : Order n} (h : ∀ v ∈ q, v ∈ p) :
    mask p &&& mask q = mask q := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hb : (mask q).testBit i with
  | false => simp
  | true =>
    obtain ⟨v, hv, he⟩ := (mask_bit q i).mp hb
    simp [(mask_bit p i).mpr ⟨v, h v hv, he⟩]

theorem mem_before {p pre q : Order n} (he : p = pre ++ q) (x : Fin n) :
    x ∈ pre ↔ pos p x < pre.length := by
  rw [pos, he, List.idxOf_append]
  by_cases h : x ∈ pre
  · simp [h, List.idxOf_lt_length_of_mem h]
  · simp [h]

theorem next_position {p pre q : Order n} {v : Fin n}
    (hd : p.Nodup) (he : p = pre ++ v :: q) : pos p v = pre.length := by
  have h : v ∉ pre := by
    intro hv
    rw [he] at hd
    exact (List.pairwise_append.mp hd).2.2 v hv v (by simp) rfl
  simp [pos, he, List.idxOf_append, h]

theorem legal_at {g : Graph n} {p pre q : Order n} {v : Fin n}
    (hp : Feasible g p) (he : p = pre ++ v :: q) : legal g (mask pre) v = true := by
  have hpos := next_position (hp.1.nodup_iff.mpr (nodup_vertices n)) he
  have hn : (mask pre).testBit v.val = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq, mask_mem, mem_before he, hpos]
    exact Nat.lt_irrefl _
  have hpred : mask pre &&& predMask g v = predMask g v := by
    apply mask_and
    intro u hu
    have h := hp.2 u v (List.mem_filter.mp hu).2
    exact (mem_before he u).mpr (by omega)
  simp [legal, hn, hpred]

theorem path_of_steps {ok : Nat → Fin n → Bool} {p : Order n}
    (hperm : p.Perm (List.finRange n))
    (h : ∀ pre v q, p = pre ++ v :: q → ok (mask pre) v = true) :
    validFrom ok 0 p := by
  have aux : ∀ q pre, p = pre ++ q → validFrom ok (mask pre) q := by
    intro q
    induction q with
    | nil =>
      intro pre he
      simp only [List.append_nil] at he
      subst pre
      exact mask_perm hperm
    | cons v q ih =>
      intro pre he
      refine ⟨h pre v q he, ?_⟩
      rw [← mask_step]
      exact ih _ (by simpa using he)
  exact aux p [] rfl

theorem path_of_feasible {g : Graph n} {p : Order n} (hp : Feasible g p) :
    validFrom (legal g) 0 p :=
  path_of_steps hp.1 (fun _ _ _ he => legal_at hp he)

theorem orderedSplit_at {g : Graph n} {p pre q : Order n} {a b : Fin n}
    (hp : Feasible g p) (he : p = pre ++ b :: q) {r : Fin n → Fin n → Bool}
    (hr : ∀ x y, Between p a b x → Eligible g a y → ¬ Between p a b y → r x y = true) :
    orderedSplit (eligibleList g a) r (mask pre) = true := by
  have hpos := next_position (hp.1.nodup_iff.mpr (nodup_vertices n)) he
  have eligible : ∀ x ∈ eligibleList g a, Eligible g a x := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have between : ∀ x ∈ eligibleList g a,
      (mask pre).testBit x.val = true ↔ Between p a b x := by
    intro x hx
    have hax := hp.2 a x (((eligible x hx).2 a).mpr rfl)
    rw [mask_mem, mem_before he]
    unfold Between
    omega
  unfold orderedSplit
  apply List.all_eq_true.mpr
  intro x hx
  cases hmx : (mask pre).testBit x.val with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    apply List.all_eq_true.mpr
    intro y hy
    cases hmy : (mask pre).testBit y.val with
    | true => simp
    | false =>
      have hny : ¬ Between p a b y := by
        rw [← between y hy, hmy]
        decide
      simp [hr x y ((between x hx).mp hmx) (eligible y hy) hny]

theorem path_of_end {g : Graph n} {a b : Fin n} {p : Order n}
    (_h : TwoSource g a b) (hp : Feasible g p) (he : EndChoice g a b p) :
    validFrom (allowed g a b) 0 p := by
  apply path_of_steps hp.1
  intro pre v q hq
  have hl := legal_at hp hq
  by_cases hv : v = b
  · subst v
    simp only [allowed, hl, Bool.true_and, Bool.or_eq_true]
    rcases he.2 with h | h
    · left
      right
      exact orderedSplit_at hp hq (fun x y hx hy hn => decide_eq_true (h x y hx hy hn))
    · right
      exact orderedSplit_at hp hq (fun x y hx hy hn => decide_eq_true (h x y hx hy hn))
  · simp [allowed, hl, hv]

/-- Number of prefix cuts crossed by this arc, starting at prefix length k. -/
def remaining (p : Order n) (k : Nat) (e : Fin n × Fin n) : Nat :=
  min (pos p e.2 - pos p e.1) (pos p e.2 + 1 - k)

theorem remaining_step {p pre q : Order n} (he : p = pre ++ q)
    (e : Fin n × Fin n) :
    remaining p pre.length e = crosses (mask pre) e + remaining p (pre.length + 1) e := by
  have hx := (mask_mem pre e.1).trans (mem_before he e.1)
  have hy := (mask_mem pre e.2).trans (mem_before he e.2)
  unfold remaining crosses
  cases ha : (mask pre).testBit e.1.val <;>
    cases hb : (mask pre).testBit e.2.val <;>
    simp [ha, hb] at hx hy ⊢ <;> omega

theorem remaining_sum_step {p pre q : Order n} (he : p = pre ++ q)
    (es : List (Fin n × Fin n)) :
    (es.map (remaining p pre.length)).sum =
      (es.map (crosses (mask pre))).sum + (es.map (remaining p (pre.length + 1))).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, remaining_step he e, ih]
    omega

theorem remaining_zero {p : Order n} (hp : p.Perm (List.finRange n))
    (es : List (Fin n × Fin n)) :
    (es.map (remaining p p.length)).sum = 0 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have ht : pos p e.2 < p.length :=
      List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (mem_vertices e.2))
    simp only [List.map_cons, List.sum_cons, ih, remaining]
    omega

theorem cost_eq_costFrom {g : Graph n} {p : Order n} (hp : Feasible g p) :
    cost g p = costFrom g 0 p := by
  have aux : ∀ q pre, p = pre ++ q →
      ((arcs g).map (remaining p pre.length)).sum = costFrom g (mask pre) q := by
    intro q
    induction q with
    | nil =>
      intro pre he
      simp only [List.append_nil] at he
      subst pre
      exact remaining_zero hp.1 _
    | cons v q ih =>
      intro pre he
      have hi := ih (pre ++ [v]) (by simpa using he)
      simp only [List.length_append, List.length_singleton, mask_step] at hi
      rw [remaining_sum_step he, hi]
      rfl
  have hzero : remaining p 0 = fun e => pos p e.2 - pos p e.1 := by
    funext e
    unfold remaining
    omega
  simpa only [List.length_nil, mask, List.foldl_nil, hzero, cost] using aux p [] rfl

end Gamma
