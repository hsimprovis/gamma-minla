import Transfer
import PairBounds

/-!
# Cutting an extension at a special middle

The elementary bound `cut_sum` charges each exception for all its partners.
The sharper `fiber_cut_sum` charges a vertex only for partners whose
prefix lengths fit in its excess at the cut. With lengths at most A/2
and multiplicity at most B, each unit of excess up to A/2 costs at most
B·⌊A/2⌋. Every special position covers this capped excess.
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

/-- Indicator of a positive excess at the chosen cut. -/
def exceptional (f : Frame) (z : Nat) (x : Point) (v : Nat) : Nat :=
  min 1 (excess f x (center f.A) v z)

/-- Every special position covers the same exceptions. -/
theorem exceptional_le_excess {w : Nat} (hx : ordinary f.A x) (hv : legalAt f x v)
    (hz : legalAt f (center f.A) z) (hw : legalAt f (center f.A) w) :
    exceptional f z x v ≤ excess f x (center f.A) v w := by
  unfold exceptional
  by_cases h : excess f x (center f.A) v w = 0
  · have he := locked_center_exact hx (cut_locked hx hv hw h) hz
    unfold excess
    rw [← he, Nat.sub_self]
    omega
  · omega

/-- The cut inequality, for either order of the ordinary vertices and
arbitrary source and sink orders. -/
theorem cut_inequality (hx : ordinary f.A x) (hy : ordinary f.A y)
    (hv : legalAt f x v) (hu : legalAt f y u) (hne : v ≠ u)
    (hz : legalAt f (center f.A) z) :
    penalty x y (cutSide z v) (cutSide z u) ≤
      excess f x y v u +
        f.A * (exceptional f z x v + exceptional f z y u) := by
  by_cases h : exceptional f z x v + exceptional f z y u = 0
  · have lx := cut_locked hx hv hz (by unfold exceptional at h; omega)
    have ly := cut_locked hy hu hz (by unfold exceptional at h; omega)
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
  · have hpos : 1 ≤ exceptional f z x v + exceptional f z y u := by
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
      (l.length - 1) * f.A * total (fun a => exceptional f z a.pt a.pos) l := by
  unfold cutEnergy ordinaryExcess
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


/-- Every value of either prefix length has at most B occurrences. -/
def boundedFibers (l : List Entry) (B : Nat) : Prop :=
  ∀ k : Nat, total (fun a => if a.pt.q = k then 1 else 0) l ≤ B ∧
    total (fun a => if a.pt.j = k then 1 else 0) l ≤ B

private theorem window_bound (l : List α) (c : α → Nat) {B : Nat}
    (hf : ∀ k, total (fun a => if c a = k then 1 else 0) l ≤ B) (lo hi : Nat) :
    total (fun a => if lo < c a ∧ c a ≤ hi then 1 else 0) l ≤ B * (hi-lo) := by
  have small (n : Nat) (hn : n ≤ lo) :
      total (fun a => if lo < c a ∧ c a ≤ n then 1 else 0) l ≤ B * (n-lo) := by
    have h := total_mono (l:=l) (g:=fun _ => 0)
      (f:=fun a => if lo < c a ∧ c a ≤ n then 1 else 0) (fun a _ => by dsimp only; split <;> omega)
    rw [total_const, Nat.mul_zero] at h
    omega
  induction hi with
  | zero => exact small _ (Nat.zero_le _)
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · have step := total_mono (l:=l)
        (f:=fun a => if lo < c a ∧ c a ≤ hi+1 then 1 else 0)
        (g:=fun a => (if lo < c a ∧ c a ≤ hi then 1 else 0) +
          (if c a = hi+1 then 1 else 0)) (fun a _ => by dsimp only; split <;> split <;> split <;> omega)
      rw [total_add] at step
      rw [show hi+1-lo = hi-lo+1 by omega, Nat.mul_succ]
      exact Nat.le_trans step (Nat.add_le_add ih (hf _))
    · exact small _ (by omega)

/-- For a left vertex, charge only larger source prefixes already available.
For a right vertex use the remaining sink prefixes instead. Both the largest
ordinary prefix and the penalty per pair are at most ⌊A/2⌋. -/
def charge (f : Frame) (z : Nat) (a b : Entry) : Nat :=
  (f.A / 2) * (if a.pos < z then
    if a.pt.q < b.pt.q ∧ b.pt.q ≤ min (before f a.pos f.A) (f.A / 2) then 1 else 0
  else
    if a.pt.j < b.pt.j ∧ b.pt.j ≤ min (after f a.pos f.A) (f.A / 2) then 1 else 0)

def cappedExcess (f : Frame) (z : Nat) (a : Entry) : Nat :=
  min (excess f a.pt (center f.A) a.pos z) (f.A / 2)

private theorem excess_at_cut (hx : ordinary f.A x)
    (hz : legalAt f (center f.A) z) :
    excess f x (center f.A) v z =
      if v < z then before f v f.A - x.q else after f v f.A - x.j := by
  unfold ordinary at hx
  have hq : before f z x.q = x.q :=
    count_all (fun i hi => hz.1 i (by simp [center]; omega))
  have hj : after f z x.j = x.j :=
    count_all (fun i hi => hz.2 i (by simp [center]; omega))
  simp only [excess, pairCount, shared, center, hq, hj]
  split <;> omega

/-- Specials on the same side give equal excess. If they straddle the
ordinary vertex, every source precedes it and every sink follows it. -/
theorem padded_excess {w : Nat} (hx : ordinary f.A x)
    (pad : 2*x.q ≤ f.A ∧ 2*x.j ≤ f.A)
    (hz : legalAt f (center f.A) z) (hw : legalAt f (center f.A) w) :
    min (excess f x (center f.A) v z) (f.A / 2) ≤ excess f x (center f.A) v w := by
  rw [excess_at_cut hx hz, excess_at_cut hx hw]
  split
  next hv =>
    have ha : after f v f.A = f.A := count_all fun i hi => Nat.lt_trans hv (hz.2 i hi)
    split <;> omega
  next hv =>
    have hb : before f v f.A = f.A := count_all fun i hi =>
      Nat.lt_of_lt_of_le (hz.1 i hi) (Nat.le_of_not_gt hv)
    split <;> omega

private theorem charge_row {B : Nat} {l : List Entry} (hf : boundedFibers l B)
    (hz : legalAt f (center f.A) z) (a : Entry) (ha : ordinary f.A a.pt) :
    total (charge f z a) l ≤ B * (f.A / 2) * cappedExcess f z a := by
  rw [cappedExcess, excess_at_cut ha hz, Nat.mul_comm B (f.A / 2), Nat.mul_assoc]
  unfold charge
  by_cases h : a.pos < z
  · simp only [if_pos h, total_mul]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (window_bound l (fun x => x.pt.q) (fun k => (hf k).1) _ _)
    exact Nat.mul_le_mul_left _ (by omega)
  · simp only [if_neg h, total_mul]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (window_bound l (fun x => x.pt.j) (fun k => (hf k).2) _ _)
    exact Nat.mul_le_mul_left _ (by omega)


private theorem ordered_charge {a b : Entry} (ha : ordinary f.A a.pt)
    (hb : ordinary f.A b.pt) (va : legalAt f a.pt a.pos) (vb : legalAt f b.pt b.pos)
    (pa : 2*a.pt.q ≤ f.A ∧ 2*a.pt.j ≤ f.A) (pb : 2*b.pt.q ≤ f.A ∧ 2*b.pt.j ≤ f.A)
    (hz : legalAt f (center f.A) z) (hab : a.pos < b.pos) :
    penalty a.pt b.pt (cutSide z a.pos) (cutSide z b.pos) ≤
      excess f a.pt b.pt a.pos b.pos + charge f z a b + charge f z b a := by
  have hbound : penalty a.pt b.pt (cutSide z a.pos) (cutSide z b.pos) ≤ f.A / 2 := by
    cases cutSide z a.pos <;> cases cutSide z b.pos <;> simp [penalty] <;> split <;> omega
  unfold ordinary at ha hb
  by_cases hl : b.pos < z
  · have ha' : a.pos < z := by omega
    have sinks : after f b.pos a.pt.j = a.pt.j :=
      count_all fun i hi => Nat.lt_trans hl (hz.2 i (by simp [center]; omega))
    have src : min a.pt.q b.pt.q ≤ before f a.pos b.pt.q := count_prefix va.1
    have available : min a.pt.q f.A ≤ before f b.pos f.A :=
      count_prefix (q:=a.pt.q) (fun i hi => Nat.lt_trans (va.1 i hi) hab)
    by_cases rev : b.pt.q < a.pt.q
    · have paid : charge f z b a = f.A / 2 := by
        simp only [charge, if_pos hl, if_pos (show b.pt.q < a.pt.q ∧
          a.pt.q ≤ min (before f b.pos f.A) (f.A / 2) by omega), Nat.mul_one]
      omega
    · simp only [penalty, inversion, cutSide, if_pos ha', if_pos hl, excess, if_pos hab,
        pairCount, shared, sinks]
      split <;> omega
  by_cases hr : a.pos < z
  · simp only [penalty, cutSide, if_pos hr, if_neg hl]
    split <;> simp
  · have src : before f a.pos b.pt.q = b.pt.q :=
      count_all fun i hi => Nat.lt_of_lt_of_le (hz.1 i (by simp [center]; omega))
        (Nat.le_of_not_gt hr)
    have sinks : min b.pt.j a.pt.j ≤ after f b.pos a.pt.j := count_prefix vb.2
    have available : min b.pt.j f.A ≤ after f a.pos f.A :=
      count_prefix (q:=b.pt.j) (fun i hi => Nat.lt_trans hab (vb.2 i hi))
    by_cases rev : a.pt.j < b.pt.j
    · have paid : charge f z a b = f.A / 2 := by
        simp only [charge, if_neg hr, if_pos (show a.pt.j < b.pt.j ∧
          b.pt.j ≤ min (after f a.pos f.A) (f.A / 2) by omega), Nat.mul_one]
      omega
    · simp only [penalty, inversion, cutSide, if_neg hr, if_neg hl, excess, if_pos hab,
        pairCount, shared, src]
      split <;> omega

private theorem sum_charges {g h d : α → α → Nat} {l : List α}
    (ok : l.Pairwise (fun a b => g a b ≤ h a b + d a b + d b a)) :
    pairs g l ≤ pairs h l + total (fun a => total (d a) l) l := by
  induction l with
  | nil => simp [pairs, total]
  | cons a xs ih =>
    have ho := List.pairwise_cons.mp ok
    have tail := ih ho.2
    have head := total_mono (f:=g a) (g:=fun b => h a b + d a b + d b a) ho.1
    rw [total_add, total_add] at head
    simp only [pairs, total]
    rw [total_add]
    omega

theorem fiber_cut_sum {B : Nat} (l : List Entry)
    (valid : ∀ v ∈ l, ordinary f.A v.pt ∧ legalAt f v.pt v.pos)
    (ord : l.Pairwise (fun a b => a.pos ≠ b.pos))
    (pad : ∀ a ∈ l, 2*a.pt.q ≤ f.A ∧ 2*a.pt.j ≤ f.A)
    (hf : boundedFibers l B) (hz : legalAt f (center f.A) z) :
    cutEnergy z l ≤ ordinaryExcess f l + B * (f.A / 2) * total (cappedExcess f z) l := by
  have rows := total_mono (l:=l) (f:=fun a => total (charge f z a) l)
    (g:=fun a => B * (f.A / 2) * cappedExcess f z a)
    (fun a ha => charge_row hf hz a (valid a ha).1)
  rw [total_mul] at rows
  apply Nat.le_trans _ (Nat.add_le_add_left rows _)
  unfold cutEnergy ordinaryExcess
  apply sum_charges
  clear rows hf
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at ord ⊢
    refine ⟨?_, ih (fun b hb => valid b (by simp [hb])) ord.2 (fun b hb => pad b (by simp [hb]))⟩
    intro b hb
    obtain ⟨ha, va⟩ := valid a (by simp)
    obtain ⟨hb', vb⟩ := valid b (by simp [hb])
    have pa := pad a (by simp)
    have pb := pad b (by simp [hb])
    have ne := ord.1 b hb
    by_cases h : a.pos < b.pos
    · exact ordered_charge ha hb' va vb pa pb hz h
    · have h' : b.pos < a.pos := by omega
      have hh := ordered_charge hb' ha vb va pb pa hz h'
      rw [penalty_symm] at hh
      simp only [excess, if_neg h, if_pos h', shared, Nat.min_comm] at hh ⊢
      omega


/-- With half-length prefixes, any legal special position yields a valid cut. -/
theorem every_cut {B : Nat} (l : List Entry) (zs : List Nat)
    (valid : ∀ v ∈ l, ordinary f.A v.pt ∧ legalAt f v.pt v.pos)
    (ord : l.Pairwise (fun a b => a.pos ≠ b.pos))
    (legal : ∀ w ∈ zs, legalAt f (center f.A) w)
    (hk : B * (f.A / 2) ≤ zs.length)
    (pad : ∀ a ∈ l, 2*a.pt.q ≤ f.A ∧ 2*a.pt.j ≤ f.A)
    (hf : boundedFibers l B) (hz : legalAt f (center f.A) z) :
    cutEnergy z l ≤ ordinaryExcess f l + total (specialExcess f l) zs := by
  apply Nat.le_trans (fiber_cut_sum l valid ord pad hf hz)
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ hk)
  rw [← total_const]
  apply total_mono
  intro w hw
  unfold specialExcess
  apply total_mono
  intro a ha
  exact padded_excess (valid a ha).1 (pad a ha) hz (legal w hw)

#print axioms every_cut

/-- Use the first special position when the list of specials is nonempty. -/
theorem exists_good_cut {B : Nat} (l : List Entry) (zs : List Nat)
    (valid : ∀ v ∈ l, ordinary f.A v.pt ∧ legalAt f v.pt v.pos)
    (ord : l.Pairwise (fun a b => a.pos ≠ b.pos))
    (hz : ∀ z ∈ zs, legalAt f (center f.A) z)
    (hpos : 0 < zs.length) (hk : B * (f.A / 2) ≤ zs.length)
    (pad : ∀ a ∈ l, 2*a.pt.q ≤ f.A ∧ 2*a.pt.j ≤ f.A)
    (hf : boundedFibers l B) :
    ∃ z ∈ zs, cutEnergy z l ≤ ordinaryExcess f l + total (specialExcess f l) zs := by
  have hmem := List.getElem_mem (l := zs) hpos
  exact ⟨zs[0], hmem, every_cut l zs valid ord hz hk pad hf (hz _ hmem)⟩

#print axioms exists_good_cut

end Gamma.Transfer
