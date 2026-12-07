import Transfer

/-!
# Aggregating the pair bounds

The pair sums concern an ordered list of ordinary middles and an arbitrary
list of central positions. Their order within the latter list is irrelevant.
-/

namespace Gamma.Transfer

def total (g : α → Nat) : List α → Nat
  | [] => 0
  | a :: xs => g a + total g xs

def pairs (g : α → α → Nat) : List α → Nat
  | [] => 0
  | a :: xs => total (g a) xs + pairs g xs

theorem total_mono {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    total f l ≤ total g l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem total_add (l : List α) (f g : α → Nat) :
    total (fun a => f a + g a) l = total f l + total g l := by
  induction l <;> simp_all [total] <;> omega

theorem total_mul (l : List α) (k : Nat) (f : α → Nat) :
    total (fun a => k * f a) l = k * total f l := by
  induction l <;> simp_all [total, Nat.mul_add]

theorem total_const (l : List α) (k : Nat) :
    total (fun _ => k) l = l.length * k := by
  induction l <;> simp_all [total, Nat.add_mul] <;> omega

theorem pairs_charge {g h : α → α → Nat} {fee : α → Nat} {l : List α}
    (ok : l.Pairwise (fun a b => g a b ≤ h a b + fee a + fee b)) :
    pairs g l ≤ pairs h l + l.length * total fee l := by
  induction l with
  | nil => simp [pairs]
  | cons a xs ih =>
    have ho := List.pairwise_cons.mp ok
    have tail := ih ho.2
    have head := total_mono (f:=g a) (g:=fun b => h a b + fee a + fee b) ho.1
    rw [total_add, total_add, total_const] at head
    simp only [pairs, total, List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega

structure Entry where
  pt : Point
  pos : Nat
  side : Side

variable (f : Frame)

def sound (v : Entry) : Prop :=
  ordinary f.A v.pt ∧ legalAt f v.pt v.pos ∧
  (locked f v.pt v.pos .L ∨ locked f v.pt v.pos .R → locked f v.pt v.pos v.side)

def fee (v : Entry) : Nat :=
  if before f v.pos f.A = v.pt.q ∨ after f v.pos f.A = v.pt.j then 0 else f.A

def actual (v u : Entry) : Nat := pairCount f v.pt u.pt v.pos u.pos

def need (v u : Entry) : Nat := shared v.pt u.pt + penalty v.pt u.pt v.side u.side

def withCenter (v : Entry) (z : Nat) : Nat :=
  if v.pos < z then pairCount f v.pt (center f.A) v.pos z
  else pairCount f (center f.A) v.pt z v.pos

theorem need_bound (hv : sound f v) (hu : sound f u) (ord : v.pos < u.pos) :
    need v u ≤ actual f v u + fee f v + fee f u := by
  have hp := pair_lower hv.2.1 hu.2.1
  have hb := penalty_bound hv.1 hu.1 v.side u.side
  unfold need actual fee
  split <;> split <;> try omega
  next h₁ h₂ =>
    have hl := hv.2.2 h₁
    have hr := hu.2.2 h₂
    have := (locked_pair hv.1 hu.1 hv.2.1 hu.2.1 ord hl hr).1
    omega

theorem all_need_bound (l : List Entry) (valid : ∀ v ∈ l, sound f v)
    (ord : l.Pairwise (fun a b => a.pos < b.pos)) :
    pairs need l ≤ pairs (actual f) l + l.length * total (fee f) l := by
  apply pairs_charge
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at ord ⊢
    exact ⟨fun b hb => need_bound f (valid a (by simp)) (valid b (by simp [hb])) (ord.1 b hb),
      ih (fun b hb => valid b (by simp [hb])) ord.2⟩

theorem fee_covered {zs : List Nat} {m : Nat} (hk : m*f.A ≤ zs.length)
    (hz : ∀ z ∈ zs, legalAt f (center f.A) z) (hv : sound f v) :
    zs.length * shared v.pt (center f.A) + m * fee f v ≤ total (withCenter f v) zs := by
  unfold fee
  split
  next h =>
    have hh := total_mono (l:=zs) (g:=withCenter f v)
      (f:=fun _ => shared v.pt (center f.A)) (fun z he =>
        Nat.le_of_eq (locked_center_exact hv.1 (hv.2.2 h) (hz z he)))
    rw [total_const] at hh
    simpa only [Nat.mul_zero, Nat.add_zero] using hh
  next h =>
    have hl : ¬ locked f v.pt v.pos .L := fun e => h (.inl e)
    have hr : ¬ locked f v.pt v.pos .R := fun e => h (.inr e)
    have hh := total_mono (l:=zs) (g:=withCenter f v)
      (f:=fun _ => shared v.pt (center f.A)+1) (fun z he =>
        free_center_bonus hv.1 hv.2.1 (hz z he) hl hr)
    rw [total_const, Nat.mul_add, Nat.mul_one] at hh
    omega

/-- Coverage from central pairs offsets all deficits at free ordinary middles. -/
theorem aggregate_lower (l : List Entry) (zs : List Nat)
    (valid : ∀ v ∈ l, sound f v) (ord : l.Pairwise (fun a b => a.pos < b.pos))
    (hz : ∀ z ∈ zs, legalAt f (center f.A) z) (hk : l.length*f.A ≤ zs.length) :
    pairs need l + total (fun v => zs.length * shared v.pt (center f.A)) l ≤
    pairs (actual f) l + total (fun v => total (withCenter f v) zs) l := by
  have h₁ := all_need_bound f l valid ord
  have h₂ := total_mono (l:=l) (fun v hv => fee_covered f hk hz (valid v hv))
  rw [total_add, total_mul, total_mul] at h₂
  rw [total_mul]
  omega

theorem total_congr {l : List α} {g h : α → Nat} (e : ∀ a ∈ l, g a = h a) :
    total g l = total h l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total, total, e a (by simp), ih (fun b hb => e b (by simp [hb]))]

theorem pairs_congr {l : List α} {g h : α → α → Nat}
    (e : l.Pairwise (fun a b => g a b = h a b)) :
    pairs g l = pairs h l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ho := List.pairwise_cons.mp e
    rw [pairs, pairs, total_congr ho.1, ih ho.2]

/-- All points have their explicit canonical position with a bounded serial
    number. The ordering assumed for the list is by these positions. -/
def onGrid (A H M : Nat) (v : Entry) : Prop :=
  ordinary A v.pt ∧ ∃ i < M, offset A M v.pt v.side i < H ∧
    v.pos = place A H M v.pt v.side i

theorem aggregate_canonical (l : List Entry) (zs : List Nat)
    (h : 0 < H) (valid : ∀ v ∈ l, onGrid A H M v)
    (ord : l.Pairwise (fun a b => a.pos < b.pos))
    (hz : ∀ z ∈ zs, legalAt (grid A H h) (center A) z) :
    pairs need l + total (fun v => zs.length * shared v.pt (center A)) l =
    pairs (actual (grid A H h)) l + total (fun v => total (withCenter (grid A H h) v) zs) l := by
  have add {a b c d : Nat} (h₁ : a = c) (h₂ : b = d) : a + b = c + d := by omega
  apply add
  · apply pairs_congr
    induction l with
    | nil => simp
    | cons a xs ih =>
      rw [List.pairwise_cons] at ord ⊢
      refine ⟨?_, ih (fun b hb => valid b (by simp [hb])) ord.2⟩
      intro b hb
      obtain ⟨ha, i, _, hi, ea⟩ := valid a (by simp)
      obtain ⟨hb', j, hj, hj', eb⟩ := valid b (by simp [hb])
      have hab := ord.1 b hb
      unfold need actual
      rw [ea, eb] at hab ⊢
      exact canonical_pair h ha hb' hj hi hj' hab
  · apply total_congr
    intro v hv
    obtain ⟨ho, i, _, hi, he⟩ := valid v hv
    have hl : locked (grid A H h) v.pt v.pos v.side := by
      rw [he]
      exact (canonical_point ho v.side h (by unfold offset; omega) hi).2
    rw [← total_const zs]
    apply total_congr
    intro z he'
    exact locked_center_exact (f:=grid A H h) ho hl (hz z he')

#print axioms aggregate_lower
#print axioms aggregate_canonical
end Gamma.Transfer
