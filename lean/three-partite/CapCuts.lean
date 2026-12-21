import CapGuard
import CapUpper

namespace Cap.Windows
open Classical
variable {m d : Nat} {W : Windows m d}
namespace Ext
variable (E : W.Ext)
theorem asymm {x y : Job m d} (h : E.lt x y) : ¬ E.lt y x :=
  fun k => E.irrefl _ (E.trans h k)

private theorem existsCut (i : Fin m) (r : Nat) (hr : r ≤ d) :
    ∃ k ≤ r, ∀ t : Fin d, t.val < r → (E.lt (.inr t) (.inl i) ↔ t.val < k) := by
  induction r with
  | zero => exact ⟨0,by omega,fun t ht => by omega⟩
  | succ r ih =>
    let s : Fin d := ⟨r,hr⟩
    by_cases h : E.lt (.inr s) (.inl i)
    · refine ⟨r+1,by omega,fun t ht => iff_of_true ?_ ht⟩
      by_cases e : t.val = r
      · rwa [show t = s from Fin.ext e]
      · exact E.trans (E.extendsArc (by simp [arc,right,left,s]; omega)) h
    · obtain ⟨k,hk,hk2⟩ := ih (by omega)
      refine ⟨k,by omega,fun t ht => ?_⟩
      by_cases e : t.val = r
      · have he : t = s := Fin.ext e
        rw [he]; exact iff_of_false h (show ¬ r < k by omega)
      · exact hk2 t (by omega)
noncomputable def cut (i : Fin m) := Classical.choose (E.existsCut i d (by omega))
theorem cut_le (i : Fin m) : E.cut i ≤ d :=
  (Classical.choose_spec (E.existsCut i d (by omega))).1
theorem before (i : Fin m) (t : Fin d) : E.lt (.inr t) (.inl i) ↔ t.val < E.cut i :=
  (Classical.choose_spec (E.existsCut i d (by omega))).2 t t.isLt
theorem after (i : Fin m) (t : Fin d) : E.lt (.inl i) (.inr t) ↔ E.cut i ≤ t.val := by
  have a := E.total (i := .inl i) (j := .inr t) (by simp)
  have b := E.before i t
  have c := E.asymm (x := .inl i) (y := .inr t)
  grind
theorem inside (i : Fin m) : W.a i ≤ E.cut i ∧ E.cut i ≤ W.b i := by
  have := W.bound i
  have := W.lt i
  have := E.cut_le i
  constructor
  · apply Nat.le_of_not_lt; intro h
    let t : Fin d := ⟨E.cut i,by omega⟩
    have a := (E.before i t).mp (E.extendsArc (by simp [arc,right,left,t]; omega))
    simp [t] at a
  · apply Nat.le_of_not_lt; intro h
    let t : Fin d := ⟨W.b i,by omega⟩
    exact Nat.not_le_of_lt h ((E.after i t).mp (E.extendsArc (by simp [arc,right,left,t])))
theorem earlier {i j : Fin m} (h : E.cut i < E.cut j) : E.lt (.inl i) (.inl j) := by
  have := E.cut_le j
  let t : Fin d := ⟨E.cut i,by omega⟩
  exact E.trans ((E.after i t).mpr (Nat.le_refl _)) ((E.before j t).mpr h)
end Ext

theorem endCut (W : Windows m d) (z : Fin m → Bool) (i : Fin m) :
    (W.endpoint z false).cut i = W.pick z i := by
  have h (t : Fin d) : t.val < (W.endpoint z false).cut i ↔ t.val < W.pick z i := by
    rw [← Ext.before]
    change (2 * t.val + 1 < (if z i = false then 2 * W.a i else 2 * W.b i) ∨
      2*t.val+1 = (if z i = false then 2 * W.a i else 2 * W.b i) ∧ _) ↔ _
    cases e : z i <;> simp [pick,e] <;> omega
  have a := (W.endpoint z false).cut_le i
  have b : W.pick z i ≤ d := by
    have := W.lt i; have := W.bound i; unfold pick; split <;> omega
  by_cases l : (W.endpoint z false).cut i < W.pick z i
  · have := h ⟨(W.endpoint z false).cut i,by omega⟩; simp at this; omega
  by_cases r : W.pick z i < (W.endpoint z false).cut i
  · have := h ⟨W.pick z i,by omega⟩; simp at this; omega
  omega
end Cap.Windows
