import Transfer
import PairBounds

/-!
# Cutting an extension at a special middle

The cut labels depend only on the positions. If a point contributes zero
excess with the special middle, the prefix on its cut side is exact.
This lets us reuse the ordered pair bound from Transfer.
-/

namespace Gamma.Transfer

def cutSide (z v : Nat) : Side := if v < z then .L else .R

/-- Excess over the two common prefixes, counting the earlier point first. -/
def excess (f : Frame) (x y : Point) (v u : Nat) : Nat :=
  (if v < u then pairCount f x y v u else pairCount f y x u v) - shared x y

variable {f : Frame} {x y : Point} {v u z : Nat}

theorem cut_locked (hx : ordinary f.A x) (hv : legalAt f x v)
    (hz : legalAt f (center f.A) z)
    (h : excess f x (center f.A) v z = 0) :
    locked f x v (cutSide z v) := by
  unfold ordinary at hx
  have hq : before f z x.q = x.q :=
    count_all (fun i hi => hz.1 i (by simp [center]; omega))
  have hj : after f z x.j = x.j :=
    count_all (fun i hi => hz.2 i (by simp [center]; omega))
  have bv : min x.q f.A ≤ before f v f.A := count_prefix hv.1
  have av : min x.j f.A ≤ after f v f.A := count_prefix hv.2
  simp only [excess, pairCount, shared, center, hq, hj] at h
  unfold cutSide
  split
  next hlt => rw [if_pos hlt] at h; unfold locked; omega
  next hge => rw [if_neg hge] at h; unfold locked; omega

/-- The cut inequality, for either order of the ordinary vertices and
arbitrary source and sink orders. -/
theorem cut_inequality (hx : ordinary f.A x) (hy : ordinary f.A y)
    (hv : legalAt f x v) (hu : legalAt f y u) (hne : v ≠ u)
    (hz : legalAt f (center f.A) z) :
    penalty x y (cutSide z v) (cutSide z u) ≤
      excess f x y v u +
        f.A * (excess f x (center f.A) v z + excess f y (center f.A) u z) := by
  by_cases h : excess f x (center f.A) v z + excess f y (center f.A) u z = 0
  · have lx := cut_locked hx hv hz (by omega)
    have ly := cut_locked hy hu hz (by omega)
    rw [h, Nat.mul_zero, Nat.add_zero]
    unfold excess
    split
    next hlt =>
      have := (locked_pair hx hy hv hu hlt lx ly).1
      omega
    next hge =>
      have := (locked_pair hy hx hu hv (by omega) ly lx).1
      rw [penalty_symm]
      unfold shared at *
      omega
  · have hpos : 1 ≤ excess f x (center f.A) v z + excess f y (center f.A) u z := by
      omega
    have hmul := Nat.mul_le_mul_left f.A hpos
    rw [Nat.mul_one] at hmul
    have := penalty_bound hx hy (cutSide z v) (cutSide z u)
    omega

#print axioms cut_inequality

/-- Each occurrence has exactly one partner for each other occurrence. -/
private theorem cut_charge {g h : α → α → Nat} {d : α → Nat} {l : List α}
    (ok : l.Pairwise (fun a b => g a b ≤ h a b + d a + d b)) :
    pairs g l ≤ pairs h l + (l.length - 1) * total d l := by
  induction l with
  | nil => simp [pairs]
  | cons a xs ih =>
    have ho := List.pairwise_cons.mp ok
    have tail := ih ho.2
    have head := total_mono (f:=g a) (g:=fun b => h a b + d a + d b) ho.1
    rw [total_add, total_add, total_const] at head
    simp only [pairs, total, List.length_cons, Nat.add_sub_cancel, Nat.mul_add]
    cases xs with
    | nil => simp [total, pairs]
    | cons b ys =>
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul] at tail head ⊢
      omega

def cutEnergy (z : Nat) (l : List Entry) : Nat :=
  pairs (fun a b => penalty a.pt b.pt (cutSide z a.pos) (cutSide z b.pos)) l

def ordinaryExcess (f : Frame) (l : List Entry) : Nat :=
  pairs (fun a b => excess f a.pt b.pt a.pos b.pos) l

def specialExcess (f : Frame) (l : List Entry) (z : Nat) : Nat :=
  total (fun a => excess f a.pt (center f.A) a.pos z) l

theorem cut_sum (l : List Entry)
    (valid : ∀ v ∈ l, ordinary f.A v.pt ∧ legalAt f v.pt v.pos)
    (ord : l.Pairwise (fun a b => a.pos ≠ b.pos))
    (hz : legalAt f (center f.A) z) :
    cutEnergy z l ≤ ordinaryExcess f l +
      (l.length - 1) * f.A * specialExcess f l z := by
  unfold cutEnergy ordinaryExcess specialExcess
  rw [Nat.mul_assoc, ← total_mul]
  apply cut_charge
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at ord ⊢
    refine ⟨?_, ih (fun b hb => valid b (by simp [hb])) ord.2⟩
    intro b hb
    obtain ⟨ha, ha'⟩ := valid a (by simp)
    obtain ⟨hb₁, hb₂⟩ := valid b (by simp [hb])
    simpa only [Nat.mul_add, Nat.add_assoc] using
      cut_inequality ha hb₁ ha' hb₂ (ord.1 b hb) hz

/-- Averaging with denominators cleared, for any common lower bound E
on cut energies (in particular, the minimum over all labelings). -/
theorem cut_average (l : List Entry) (zs : List Nat) (E : Nat)
    (valid : ∀ v ∈ l, ordinary f.A v.pt ∧ legalAt f v.pt v.pos)
    (ord : l.Pairwise (fun a b => a.pos ≠ b.pos))
    (hz : ∀ z ∈ zs, legalAt f (center f.A) z)
    (hE : ∀ z ∈ zs, E ≤ cutEnergy z l)
    (hpos : 0 < zs.length) (hk : (l.length - 1) * f.A ≤ zs.length) :
    E ≤ ordinaryExcess f l + total (specialExcess f l) zs := by
  have lower := total_mono (f:=fun _ => E) (g:=fun z => cutEnergy z l) hE
  have upper := total_mono (l:=zs) (fun z he => cut_sum l valid ord (hz z he))
  rw [total_const] at lower
  rw [total_add, total_const, total_mul] at upper
  have charge := Nat.mul_le_mul_right (total (specialExcess f l) zs) hk
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [Nat.mul_add]
  omega

#print axioms cut_average

/-- At least one special position realizes a cut within the entire
two-middle excess budget when K = mA and K is positive. -/
theorem exists_good_cut (l : List Entry) (zs : List Nat)
    (valid : ∀ v ∈ l, ordinary f.A v.pt ∧ legalAt f v.pt v.pos)
    (ord : l.Pairwise (fun a b => a.pos ≠ b.pos))
    (hz : ∀ z ∈ zs, legalAt f (center f.A) z)
    (hpos : 0 < zs.length) (hk : zs.length = l.length * f.A) :
    ∃ z ∈ zs, cutEnergy z l ≤ ordinaryExcess f l + total (specialExcess f l) zs := by
  apply Classical.byContradiction
  intro hn
  let b := ordinaryExcess f l + total (specialExcess f l) zs
  have he : ∀ z ∈ zs, b + 1 ≤ cutEnergy z l := by
    intro z hz'
    exact Nat.lt_of_not_ge (fun h => hn ⟨z, hz', h⟩)
  have hcoef : (l.length - 1) * f.A ≤ zs.length := by
    rw [hk]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  exact Nat.not_succ_le_self b (cut_average l zs (b+1) valid ord hz he hpos hcoef)

#print axioms exists_good_cut

end Gamma.Transfer
