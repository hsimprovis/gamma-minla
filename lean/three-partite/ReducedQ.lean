import Reduction
import Independent

/-!
# The independent set test used in the reduction

The upper triangle encodes the undirected input graph. Edge weights are
endpoint distances in that encoding. The robust theorem is conditional on
the given two bounds.
-/

namespace Gamma.Reduction

variable {n : Nat}

def weighted (g : Graph n) : List (IS.Edge n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter (fun v => u.val < v.val && g u v)).map fun v =>
      ⟨u, v, v.val - u.val⟩

theorem weighted_pairs (g : Graph n) :
    (weighted g).map (fun e => (e.u.val, e.v.val)) = pairs g := by
  simp [weighted, pairs, List.map_flatMap, Function.comp_def]

theorem weighted_spec (g : Graph n) (e : IS.Edge n) :
    e ∈ weighted g ↔ e.u.val < e.v.val ∧ g e.u e.v = true ∧ e.w = e.v.val - e.u.val := by
  simp only [weighted, List.mem_flatMap, List.mem_map, List.mem_filter, mem_vertices,
    true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, ⟨hl, he⟩, rfl⟩
    exact ⟨hl, he, rfl⟩
  · rintro ⟨hl, he, hw⟩
    exact ⟨e.u, e.v, ⟨hl, he⟩, by rw [← hw]⟩

theorem weighted_positive (g : Graph n) (e : IS.Edge n) (h : e ∈ weighted g) :
    1 ≤ e.w := by
  obtain ⟨hl, _, hw⟩ := (weighted_spec g e).mp h
  omega

theorem independent_spec (g : Graph n) (k : Nat) :
    independentYes g k ↔ IS.HasIS (weighted g) k := by
  constructor
  · rintro ⟨s, hd, hk, hi⟩
    refine ⟨s, hd, ?_, hk⟩
    intro e he hx
    obtain ⟨hl, he, _⟩ := (weighted_spec g e).mp he
    have := hi e.u hx.1 e.v hx.2 hl
    simp [he] at this
  · rintro ⟨s, hd, hi, hk⟩
    refine ⟨s, hd, hk, ?_⟩
    intro u hu v hv hl
    apply Bool.eq_false_iff.mpr
    intro he
    let e : IS.Edge n := ⟨u, v, v.val - u.val⟩
    exact hi e ((weighted_spec g e).mpr ⟨hl, he, rfl⟩) ⟨hu, hv⟩

theorem quadratic_spec (g : Graph n) (k : Nat) :
    independentYes g k ↔ ∃ s, s.Nodup ∧ (k : Int) ≤ IS.score (weighted g) s :=
  (independent_spec g k).trans (IS.score_threshold _ (weighted_positive g) k)

theorem robust_spec {α : Type} (ok : α → Prop) (value : α → Int)
    (g : Graph n) (B scale err : Int) (hs : 0 ≤ scale) (hg : 2 * err ≤ scale)
    (upper : ∀ s : List (Fin n), s.Nodup → ∃ t, ok t ∧
      value t ≤ B - scale * IS.score (weighted g) s + err)
    (lower : ∀ t, ok t → ∃ s : List (Fin n), s.Nodup ∧
      B - scale * IS.score (weighted g) s - err < value t)
    (k : Nat) :
    independentYes g k ↔ ∃ t, ok t ∧ value t ≤ B - scale * (k : Int) + err :=
  (independent_spec g k).trans
    (IS.robust_threshold ok value _ (weighted_positive g) B scale err hs hg upper lower k)

/-! ## Cancellation of the one-endpoint charges -/

def incidence (es : List (IS.Edge n)) (v : Fin n) : Nat :=
  (es.map fun e => if e.u = v then e.w else 0).sum

def frontWeight (es : List (IS.Edge n)) (s : List (Fin n)) : Nat :=
  (es.map fun e => if e.u ∈ s then e.w else 0).sum

def copies (es : List (IS.Edge n)) (halfL : Nat) (i : Fin n) : Nat :=
  halfL + (2 * halfL) * incidence es i

/-- The copy count uses exactly the input pairs of reduceEdges. -/
theorem copies_pairs (g : Graph n) (halfL : Nat) (v : Fin n) :
    copies (weighted g) halfL v = (2 * halfL) / 2 + 2 * halfL *
      ((pairs g).map (fun (a,j) => if a = v.val then j-a else 0)).sum := by
  unfold copies incidence
  rw [← weighted_pairs g, List.map_map]
  have h : (2 * halfL) / 2 = halfL := by omega
  rw [h]
  congr 3
  apply List.map_congr_left
  intro e he
  have hw := ((weighted_spec g e).mp he).2.2
  simp [hw, Fin.ext_iff]

private theorem split_sum {α : Type} (f k : α → Nat) (l : List α) :
    (l.map fun x => f x + k x).sum = (l.map f).sum + (l.map k).sum := by
  induction l with
  | nil => simp
  | cons _ l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem one_hit (u : Fin n) (w : Nat) (s : List (Fin n)) (hd : s.Nodup) :
    (s.map fun v => if u = v then w else 0).sum = if u ∈ s then w else 0 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons, ih hs]
    by_cases he : u = x <;> simp [he, hx]

theorem incidence_sum (es : List (IS.Edge n)) (s : List (Fin n)) (hd : s.Nodup) :
    (s.map (incidence es)).sum = frontWeight es s := by
  induction es with
  | nil =>
    change (s.map (fun _ => 0)).sum = 0
    clear hd
    induction s <;> simp_all
  | cons e es ih =>
    have ht : incidence (e :: es) = fun v => (if e.u = v then e.w else 0) + incidence es v := by
      funext v
      simp [incidence]
    rw [ht, split_sum, one_hit e.u e.w s hd, ih]
    simp [frontWeight]

theorem copies_sum (es : List (IS.Edge n)) (halfL : Nat) (s : List (Fin n)) (hd : s.Nodup) :
    (s.map (copies es halfL)).sum =
      halfL * s.length + (2 * halfL) * frontWeight es s := by
  rw [← incidence_sum es s hd]
  clear hd
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, copies, Nat.mul_add,
      Nat.mul_one]
    omega

/-- Rounded total after optimizing the individual probes, with the
configuration-independent contribution collected in B. -/
def rounded (es : List (IS.Edge n)) (halfL : Nat) (B M : Int) (s : List (Fin n)) : Int :=
  B - M * ((s.map (copies es halfL)).sum : Int) +
    M * (2 * (halfL : Int)) * ((frontWeight es s : Int) + (IS.penalty es s : Int))

theorem rounded_score (es : List (IS.Edge n)) (halfL : Nat) (B M : Int)
    (s : List (Fin n)) (hd : s.Nodup) :
    rounded es halfL B M s = B - M * (halfL : Int) * IS.score es s := by
  simp only [rounded, IS.score, copies_sum es halfL s hd, Int.natCast_add, Int.natCast_mul]
  grind

end Gamma.Reduction
