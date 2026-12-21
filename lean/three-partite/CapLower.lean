import CapBase

/-! A quantitative obstruction to fractional dimension two.
The bit of a mobile records whether it precedes its first internal guard.
Even extensions that place mobiles inside their windows obey the local bound. -/
namespace Cap.Windows
open Classical
variable {m d : Nat} (W : Windows m d)

private def firstIn (i : Fin m) : Job m d :=
  .inr ⟨W.a i, Nat.lt_of_lt_of_le (W.lt i) (W.bound i)⟩

private def lastIn (i : Fin m) : Job m d :=
  .inr ⟨W.b i - 1, by have := W.lt i; have := W.bound i; omega⟩

private noncomputable def earlyBit (e : W.Ext) (i : Fin m) : Bool :=
  decide (e.lt (.inl i) (W.firstIn i))

private noncomputable def sameBit (e : W.Ext) (i j : Fin m) : Nat :=
  if W.earlyBit e i = W.earlyBit e j then 1 else 0

private theorem indicatorBound (p q r s : Prop)
    (ps : p → s → False) (qr : q → r → False) (rs : r → s → False) :
    (if decide p = decide q then 1 else 0) + (if p then 1 else 0) +
      (if q then 1 else 0) + 2 * (if r then 1 else 0) + 2 * (if s then 1 else 0) ≤ 3 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp_all

/-- At a crossing the reverse order excludes both an early first job
and a second job past its last guard. -/
private theorem localBound (e : W.Ext) {i j : Fin m} (h : W.cross i j) :
    W.sameBit e i j + (if e.lt (.inl i) (W.firstIn i) then 1 else 0) +
      (if e.lt (.inl j) (W.firstIn j) then 1 else 0) +
      2 * (if e.lt (W.lastIn j) (.inl j) then 1 else 0) +
      2 * (if e.lt (.inl j) (.inl i) then 1 else 0) ≤ 3 := by
  obtain ⟨ha, hb, hc⟩ := h
  have a : e.lt (W.firstIn i) (.inl j) := e.extendsArc (by
    simp only [arc, firstIn, left, right]; omega)
  have b : e.lt (W.firstIn j) (W.lastIn j) := e.extendsArc (by
    simp only [arc, firstIn, lastIn, left, right]; omega)
  have c : e.lt (.inl i) (W.lastIn j) := e.extendsArc (by
    simp only [arc, lastIn, left, right]; omega)
  exact indicatorBound _ _ _ _
    (fun p s => e.irrefl _ (e.trans s (e.trans p a)))
    (fun q r => e.irrefl _ (e.trans q (e.trans b r)))
    (fun r s => e.irrefl _ (e.trans r (e.trans s c)))

private noncomputable def badCount (xs : List W.Ext) (i j : Fin m) : Nat :=
  (xs.map fun e => W.sameBit e i j).sum

private theorem crossingBound {xs : List W.Ext} {k : Nat} (hf : W.Fold xs k)
    {i j : Fin m} (h : W.cross i j) :
    W.badCount xs i j + 6 * k ≤ 3 * xs.length := by
  have hb (ys : List W.Ext) :
      W.badCount ys i j + W.hits ys (.inl i) (W.firstIn i) +
        W.hits ys (.inl j) (W.firstIn j) +
        2 * W.hits ys (W.lastIn j) (.inl j) +
        2 * W.hits ys (.inl j) (.inl i) ≤ 3 * ys.length := by
    induction ys with
    | nil => simp [badCount, hits]
    | cons e ys ih =>
      have := W.localBound e h
      simp only [badCount, hits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  have f (x : Fin m) : W.inc (.inl x) (W.firstIn x) := by
    have := W.lt x
    simp [inc, arc, firstIn, left, right]; omega
  have l : W.inc (W.lastIn j) (.inl j) := by
    have := W.lt j
    simp [inc, arc, lastIn, left, right]; omega
  have rev : W.inc (.inl j) (.inl i) := by
    obtain ⟨ha,hb,hc⟩ := h
    have ne : j ≠ i := fun he => Nat.lt_irrefl _ (he ▸ ha)
    simp [inc, arc, left, right, ne]; omega
  have := hb xs
  have h₁ := hf _ _ (f i)
  have h₂ := hf _ _ (f j)
  have h₃ := hf _ _ l
  have h₄ := hf _ _ rev
  omega


/-- Any finite crossing obstruction suffices, including an odd closed walk.
Repeated edges are allowed. -/
def Obstruction (es : List (Fin m × Fin m)) : Prop :=
  (∀ p ∈ es, W.cross p.1 p.2) ∧
  (∀ color : Fin m → Bool, ∃ p ∈ es, color p.1 = color p.2)

def NonBipartite : Prop :=
  ∀ color : Fin m → Bool, ∃ i j, W.cross i j ∧ color i = color j

/-- A single positive denominator works simultaneously for all multiplicities. -/
def StrictLower : Prop :=
  ∃ c : Nat, 0 < c ∧ ∀ (xs : List W.Ext) (k : Nat),
    W.Fold xs k → (2*c+2)*k ≤ c*xs.length

private theorem obstruction_of_nonBipartite (h : W.NonBipartite) :
    ∃ es, W.Obstruction es := by
  have mem (i : Fin m) : i ∈ List.finRange m := by
    refine List.mem_iff_getElem.mpr ⟨i.val, by simp, ?_⟩
    simp
  let pairs := (List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i,j)
  refine ⟨pairs.filter (fun p => decide (W.cross p.1 p.2)), ?_, ?_⟩
  · intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · intro color
    obtain ⟨i,j,hc,he⟩ := h color
    exact ⟨(i,j), List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨i,mem i,List.mem_map.mpr ⟨j,mem j,rfl⟩⟩, decide_eq_true hc⟩, he⟩

private theorem sumLower {es : List (Fin m × Fin m)} (h : W.Obstruction es)
    (xs : List W.Ext) :
    xs.length ≤ (es.map fun p => W.badCount xs p.1 p.2).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons e xs ih =>
    obtain ⟨p, hp, he⟩ := h.2 (W.earlyBit e)
    have aux (ys : List (Fin m × Fin m)) :
        (ys.map fun q => W.badCount xs q.1 q.2).sum + (if p ∈ ys then 1 else 0) ≤
        (ys.map fun q => W.badCount (e :: xs) q.1 q.2).sum := by
      induction ys with
      | nil => simp
      | cons q ys ha =>
        have hq : W.badCount (e :: xs) q.1 q.2 =
            W.sameBit e q.1 q.2 + W.badCount xs q.1 q.2 := by simp [badCount]
        simp only [List.map_cons, List.sum_cons, hq, List.mem_cons]
        by_cases eq : p = q
        · subst q
          simp [sameBit, he]
          omega
        · simp only [eq, false_or]
          omega
    have := aux es
    simp only [hp, ↓reduceIte] at this
    rw [List.length_cons]
    omega

/-- If there are r edges in an obstruction then every k-fold realizer
has length at least 6r k / (3r - 1). -/
theorem obstructionBound {es : List (Fin m × Fin m)} (h : W.Obstruction es)
    (xs : List W.Ext) (k : Nat) (hf : W.Fold xs k) :
    xs.length + es.length * (6*k) ≤ es.length * (3*xs.length) := by
  have aux (ys : List (Fin m × Fin m)) (hy : ∀ p ∈ ys, W.cross p.1 p.2) :
      (ys.map fun p => W.badCount xs p.1 p.2).sum + ys.length * (6*k) ≤
        ys.length * (3*xs.length) := by
    induction ys with
    | nil => simp
    | cons p ys ih =>
      have h₁ := W.crossingBound hf (hy p (by simp))
      have h₂ := ih (fun q hq => hy q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.succ_mul, Nat.succ_mul ys.length]
      omega
  exact Nat.le_trans (Nat.add_le_add_right (W.sumLower h xs) _) (aux es h.1)

theorem strictLower (h : W.NonBipartite) : W.StrictLower := by
  obtain ⟨es, he⟩ := W.obstruction_of_nonBipartite h
  obtain ⟨p,hp,_⟩ := he.2 (fun _ => false)
  have pos := List.length_pos_of_mem hp
  refine ⟨3 * es.length - 1, by omega, ?_⟩
  intro xs k hf
  have hb := W.obstructionBound he xs k hf
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm es.length 6,
    Nat.mul_comm es.length 3] at hb
  rw [show 2 * (3 * es.length - 1) + 2 = 6 * es.length by omega,
    Nat.sub_mul, Nat.one_mul]
  omega

end Cap.Windows
