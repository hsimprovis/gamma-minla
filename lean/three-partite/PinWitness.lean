import PinnedDefs

namespace Gamma.Reduction.Layout
open Transfer
local notation "T" => Transfer.total

/-- Count each cross pair of two disjoint subfamilies once. -/
private theorem cross_floor (l : List α) (g h : α → Nat) (c : α → α → Nat)
    (hd : ∀ a ∈ l, g a * h a = 0)
    (hc : ∀ a ∈ l, ∀ b ∈ l, g a * h b + h a * g b ≤ c a b) :
    T g l * T h l ≤ Transfer.pairs c l := by
  induction l with
  | nil => simp [Transfer.total,Transfer.pairs]
  | cons a l ih =>
    have h₁ := ih (fun b hb => hd b (by simp [hb]))
      (fun b hb d he => hc b (by simp [hb]) d (by simp [he]))
    have h₂ := total_mono (l:=l) (f:=fun b => g a * h b + h a * g b) (g:=c a)
      (fun b hb => hc a (by simp) b (by simp [hb]))
    rw [total_add,total_mul,total_mul] at h₂
    rw [Transfer.total,Transfer.total,Transfer.pairs,Nat.add_mul,Nat.mul_add,Nat.mul_add,
      hd a (by simp), Nat.mul_comm (T g l) (h a)]
    omega

variable {f : Frame} {l : List Entry} {z W : Nat} {zs : List Nat}

private def hit (f : Frame) (z : Nat) (x : Point) (a : Entry) :=
  if a.pt = x ∧ excess f a.pt (center f.A) a.pos z = 0 then 1 else 0

private theorem hit_mass
    (valid : ∀ v ∈ l, ordinary f.A v.pt ∧ legalAt f v.pt v.pos)
    (hz : legalAt f (center f.A) z) (legal : ∀ w ∈ zs, legalAt f (center f.A) w)
    (hw : W ≤ zs.length) (low : T (specialExcess f l) zs < W^2/8)
    (x : Point) (hx : W ≤ T (fun a => if a.pt = x then 1 else 0) l) :
    W ≤ 2 * T (hit f z x) l := by
  let bad := fun a : Entry => exceptional f z a.pt a.pos
  have covered : W * T bad l ≤ T (specialExcess f l) zs := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ hw)
    rw [← total_const]
    apply total_mono
    intro w h
    apply total_mono
    intro a ha
    exact exceptional_le_excess (valid a ha).1 (valid a ha).2 hz (legal w h)
  have tiny : 2 * T bad l ≤ W := by
    apply Classical.byContradiction
    intro h
    have hm := Nat.mul_le_mul_left W (show W ≤ 2 * T bad l by omega)
    rw [Nat.mul_left_comm W 2] at hm
    rw [Nat.pow_two] at low
    omega
  have count := total_mono (l:=l) (f:=fun a => if a.pt = x then 1 else 0)
    (g:=fun a => hit f z x a + bad a) (fun a _ => by
      dsimp only [hit,bad,exceptional]
      by_cases e : a.pt = x
      · simp only [e, true_and, if_true]; split <;> omega
      · simp [e])
  rw [total_add] at count
  omega

/-- A low-cost cut must exhibit a locked job of either requested side at this site. -/
theorem pin_witness
    (valid : ∀ v ∈ l, ordinary f.A v.pt ∧ legalAt f v.pt v.pos)
    (hz : legalAt f (center f.A) z) (legal : ∀ w ∈ zs, legalAt f (center f.A) w)
    (hw : W ≤ zs.length) (low : T (specialExcess f l) zs < W^2/8)
    (cheap : cutEnergy z l < W^2/8)
    {t : Nat} {x y : Point} (nx : NearSite t x) (ny : NearSite t y) (inv : inversion x y)
    (hx : W ≤ T (fun a => if a.pt = x then 1 else 0) l)
    (hy : W ≤ T (fun a => if a.pt = y then 1 else 0) l)
    (b : Side) : ∃ v ∈ l, NearSite t v.pt ∧ locked f v.pt v.pos b := by
  apply Classical.byContradiction
  intro no
  have ax := hit_mass valid hz legal hw low x hx
  have ay := hit_mass valid hz legal hw low y hy
  have ne : x ≠ y := by intro e; subst y; unfold inversion at inv; omega
  have other (a : Entry) (ha : a ∈ l) (near : NearSite t a.pt)
      (e : excess f a.pt (center f.A) a.pos z = 0) : cutSide z a.pos ≠ b := by
    intro eq
    have lock := cut_locked (valid a ha).1 (valid a ha).2 hz e
    rw [eq] at lock
    exact no ⟨a,ha,near,lock⟩
  have positive (a d : Entry) (ha : a ∈ l) (hd : d ∈ l)
      (ea : a.pt = x ∧ excess f a.pt (center f.A) a.pos z = 0)
      (ed : d.pt = y ∧ excess f d.pt (center f.A) d.pos z = 0) :
      1 ≤ penalty a.pt d.pt (cutSide z a.pos) (cutSide z d.pos) := by
    have oa := other a ha (ea.1.symm ▸ nx) ea.2
    have od := other d hd (ed.1.symm ▸ ny) ed.2
    have same : cutSide z a.pos = cutSide z d.pos := by
      cases b <;> cases h : cutSide z a.pos <;> cases k : cutSide z d.pos <;> simp_all
    rw [ea.1, ed.1, same]
    cases cutSide z d.pos <;> simp only [penalty, if_pos inv] <;>
      unfold inversion at inv <;> omega
  have cross : T (hit f z x) l * T (hit f z y) l ≤ cutEnergy z l := by
    apply cross_floor
    · intro a _
      unfold hit
      by_cases e : a.pt = x
      · simp [e, ne]
      · simp [e]
    · intro a ha d hd
      unfold hit
      split
      next ea =>
        have h : a.pt ≠ y := ea.1.symm ▸ ne
        simp only [h, false_and, if_false, Nat.zero_mul,Nat.add_zero,Nat.one_mul]
        split
        · exact positive a d ha hd ea (by assumption)
        · omega
      next =>
        simp only [Nat.zero_mul, Nat.zero_add]
        split
        next ea =>
          rw [Nat.one_mul]
          split
          · rw [penalty_symm]; exact positive d a hd ha (by assumption) ea
          · omega
        next => simp
  have prod := Nat.mul_le_mul ax ay
  rw [Nat.mul_assoc, Nat.mul_left_comm (T (hit f z x) l) 2] at prod
  rw [Nat.pow_two] at cheap
  omega

end Gamma.Reduction.Layout
