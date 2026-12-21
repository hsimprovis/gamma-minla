import CapBase

/-! Endpoint extensions for an interval order with guards.
Each residue gives two complementary extensions. A missed direction can
only point backwards across a monochromatic crossing. -/
namespace Cap.Windows
open Classical
variable {m d R : Nat} (W : Windows m d)

private def idx : Job m d → Nat
  | .inl i => i.val
  | .inr t => m + t.val

private theorem distinct {x y : Job m d} (h : x ≠ y) : idx x ≠ idx y := by
  cases x <;> cases y <;> simp [idx] at * <;> omega

private def pos (c : Fin m → Bool) (flip : Bool) : Job m d → Nat
  | .inl i => if c i = flip then 2 * W.a i else 2 * W.b i
  | .inr t => 2 * t.val + 1

private theorem pos_bounds (c : Fin m → Bool) (f : Bool) (x : Job m d) :
    W.left x ≤ W.pos c f x ∧ W.pos c f x ≤ W.right x := by
  cases x with
  | inl i => have := W.lt i; simp only [pos, left, right]; split <;> omega
  | inr t => exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- Break ties in opposite directions in the two extensions. -/
def endpoint (c : Fin m → Bool) (flip : Bool) : W.Ext where
  lt x y := W.pos c flip x < W.pos c flip y ∨
    W.pos c flip x = W.pos c flip y ∧
      (if flip then idx y < idx x else idx x < idx y)
  irrefl x := by cases flip <;> simp
  trans := by intros; cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega
  total {x y} h := by
    have := distinct h
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  extendsArc {x y} h := by
    have := W.pos_bounds c flip x
    have := W.pos_bounds c flip y
    unfold arc at h
    left; omega

def twin (c : Fin m → Bool) : List W.Ext := [W.endpoint c false, W.endpoint c true]

private theorem hit_append (s t : List W.Ext) (x y : Job m d) :
    W.hits (s ++ t) x y = W.hits s x y + W.hits t x y := by simp [hits]

private theorem missed (c : Fin m → Bool) (x y : Job m d)
    (incXY : W.inc x y) (h : W.hits (W.twin c) x y = 0) :
    ∃ i j, x = .inl j ∧ y = .inl i ∧ W.cross i j ∧ c i = c j := by
  obtain ⟨ne, nxy, nyx⟩ := incXY
  have hn : ¬(W.endpoint c false).lt x y ∧ ¬(W.endpoint c true).lt x y := by
    simp only [hits, twin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    split at h <;> split at h <;> simp_all
  cases x <;> cases y <;> simp [arc, left, right, endpoint, pos, idx] at nxy nyx ne hn
  · rename_i j i
    refine ⟨i, j, rfl, rfl, ?_⟩
    have := W.apart j i
    have := W.sep i j
    have := W.lt i
    have := W.lt j
    unfold cross
    cases hi : c i <;> cases hj : c j <;> simp [hi, hj] at hn ⊢ <;> omega
  · rename_i j t
    cases hj : c j <;> simp [hj] at hn <;> omega
  · rename_i t i
    cases hi : c i <;> simp [hi] at hn <;> omega
  · omega

/-- Only one residue may make a crossing monochromatic. -/
def Almost (c : Fin R → Fin m → Bool) :=
  ∀ i j, W.cross i j → ∃ h : Fin R, ∀ k, k ≠ h → c k i ≠ c k j

/-- Fix the omitted contacts for a particular residue. -/
def Repair (c p : Fin m → Bool) :=
  ∀ i j, W.cross i j → c i = c j → p i = true ∧ p j = false

theorem three_of_repair (c p : Fin m → Bool) (hp : W.Repair c p) :
    ∃ xs : List W.Ext, xs.length = 3 ∧ W.Fold xs 1 := by
  refine ⟨W.twin c ++ [W.endpoint p false], rfl, ?_⟩
  intro x y h
  rw [hit_append]
  by_cases hz : W.hits (W.twin c) x y = 0
  · obtain ⟨i, j, rfl, rfl, hij, eq⟩ := W.missed c x y h hz
    obtain ⟨pi, pj⟩ := hp i j hij eq
    have rev : (W.endpoint p false).lt (.inl j) (.inl i) := by
      left
      simp [pos, pi, pj]
      exact hij.2.1
    simp [hits, rev]
  · omega

private theorem one_exception (c : Fin R → Fin m → Bool) (hc : W.Almost c)
    (x y : Job m d) (h : W.inc x y) (hR : 0 < R) :
    ∃ r : Fin R, ∀ k, k ≠ r → 1 ≤ W.hits (W.twin (c k)) x y := by
  by_cases hz : ∃ k, W.hits (W.twin (c k)) x y = 0
  · obtain ⟨k, hk⟩ := hz
    obtain ⟨i, j, rfl, rfl, hij, _⟩ := W.missed _ x y h hk
    obtain ⟨r, hr⟩ := hc i j hij
    refine ⟨r, fun t ht => ?_⟩
    apply Nat.pos_of_ne_zero
    intro h0
    obtain ⟨i', j', e1, e2, _, hC⟩ := W.missed (c t) _ _ h h0
    cases e1; cases e2
    exact hr t ht hC
  · exact ⟨⟨0, hR⟩, fun k _ => Nat.pos_of_ne_zero (fun h0 => hz ⟨k, h0⟩)⟩

private theorem hit_count (c : Fin R → Fin m → Bool) (x y : Job m d)
    (r : Fin R) (hr : ∀ k, k ≠ r → 1 ≤ W.hits (W.twin (c k)) x y)
    (s : List (Fin R)) (hs : s.Nodup) :
    s.length ≤ W.hits (s.flatMap (fun k => W.twin (c k))) x y + if r ∈ s then 1 else 0 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hks, hs⟩ := List.nodup_cons.mp hs
    have := ih hs
    simp only [List.flatMap_cons, hit_append, List.length_cons, List.mem_cons]
    by_cases he : k = r
    · subst k; simp [hks] at this ⊢; omega
    · have := hr k he
      simp only [Ne.symm he, false_or]
      omega

theorem fractional_of_almost (hR : 2 ≤ R) (c : Fin R → Fin m → Bool) (hc : W.Almost c) :
    ∃ xs : List W.Ext, xs.length = 2 * R ∧ W.Fold xs (R - 1) := by
  refine ⟨(List.finRange R).flatMap (fun k => W.twin (c k)), ?_, ?_⟩
  · have aux (s : List (Fin R)) : (s.flatMap (fun k => W.twin (c k))).length = 2 * s.length := by
      induction s with
      | nil => rfl
      | cons k s ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have hx : (W.twin (c k)).length = 2 := rfl
        omega
    rw [aux, List.length_finRange]
  · intro x y h
    obtain ⟨r, hr⟩ := W.one_exception c hc x y h (by omega)
    have nodup : (List.finRange R).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      simp [List.getElem_finRange]
      omega
    have := W.hit_count c x y r hr (List.finRange R) nodup
    rw [List.length_finRange] at this
    split at this <;> omega

end Cap.Windows
