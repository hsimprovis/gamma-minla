import Std

namespace Audit2012.Forward

variable {n m : Nat}

def before (lo : Fin m → Fin n) (i : Nat) :=
  (List.finRange m).countP (fun e => (lo e).val < i)

def owned (lo : Fin m → Fin n) (i : Nat) :=
  (List.finRange m).filter (fun e => (lo e).val = i)

def degree (lo : Fin m → Fin n) (i : Nat) := (owned lo i).length
def serial (lo : Fin m → Fin n) (e : Fin m) := (owned lo (lo e).val).idxOf e

private theorem countStep (l : List α) (f : α → Nat) (i : Nat) :
    l.countP (fun e => f e < i+1) =
      l.countP (fun e => f e < i) + l.countP (fun e => f e = i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    split <;> split <;> split <;> simp_all <;> omega

theorem before_succ (lo : Fin m → Fin n) (i : Nat) :
    before lo (i+1) = before lo i + degree lo i := by
  simpa only [before,degree,owned,← List.countP_eq_length_filter] using
    countStep (List.finRange m) (fun e => (lo e).val) i

theorem before_mono (lo : Fin m → Fin n) {i j : Nat} (h : i ≤ j) :
    before lo i ≤ before lo j := by
  exact List.countP_mono_left (by intro x _; simp; omega)

theorem before_bound (lo : Fin m → Fin n) (i : Nat) : before lo i ≤ m := by
  simpa only [before, List.length_finRange] using
    (List.countP_le_length (p := fun e : Fin m => decide ((lo e).val < i))
      (l := List.finRange m))

theorem before_zero (lo : Fin m → Fin n) : before lo 0 = 0 := by simp [before]
theorem before_last (lo : Fin m → Fin n) : before lo n = m := by
  unfold before
  conv => rhs; rw [← List.length_finRange (n := m)]
  exact List.countP_eq_length.mpr (by intro e _; simp)

theorem mem_owned (lo : Fin m → Fin n) (e : Fin m) : e ∈ owned lo (lo e).val := by
  simp [owned]
  exact List.mem_ofFn.mpr ⟨e,rfl⟩

theorem serial_lt (lo : Fin m → Fin n) (e : Fin m) :
    serial lo e < degree lo (lo e).val := List.idxOf_lt_length_of_mem (mem_owned lo e)

private theorem idx_inj {l : List α} [BEq α] [LawfulBEq α] {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (h : l.idxOf x = l.idxOf y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    cases hax : a == x <;> cases hay : a == y <;>
      simp only [List.idxOf_cons, hax,hay, Bool.cond_true,Bool.cond_false] at h
    · exact ih (List.mem_cons.mp hx |>.resolve_left (by intro he; simp [he] at hax))
        (List.mem_cons.mp hy |>.resolve_left (by intro he; simp [he] at hay)) (by omega)
    · omega
    · omega
    · exact (eq_of_beq hax).symm.trans (eq_of_beq hay)

theorem serial_inj (lo : Fin m → Fin n) {e f : Fin m}
    (h : lo e = lo f) (hs : serial lo e = serial lo f) : e=f := by
  unfold serial at hs
  rw [h] at hs
  exact idx_inj (h ▸ mem_owned lo e) (mem_owned lo f) hs

/-- Every vertex in block i lies between its start and the next start. -/
def start (lo : Fin m → Fin n) (t i : Nat) := (t+1)*i + before lo i

theorem start_step (lo : Fin m → Fin n) (t i : Nat) :
    start lo t (i+1) = start lo t i + t + degree lo i + 1 := by
  simp only [start,before_succ,Nat.mul_succ]
  omega

theorem start_mono (lo : Fin m → Fin n) (t : Nat) {i j : Nat} (h : i ≤ j) :
    start lo t i ≤ start lo t j := Nat.add_le_add (Nat.mul_le_mul_left _ h) (before_mono lo h)

def sinkPos (lo : Fin m → Fin n) (t : Nat) (i : Fin n) :=
  start lo t i.val + t + degree lo i.val
def leafPos (lo : Fin m → Fin n) (t : Nat) (i : Fin n) (k : Fin t) :=
  start lo t i.val + (t-1-k.val)
def edgePos (lo : Fin m → Fin n) (t : Nat) (e : Fin m) :=
  start lo t (lo e).val + t + serial lo e

theorem leaf_distance (lo : Fin m → Fin n) (t : Nat) (i : Fin n) (k : Fin t) :
    sinkPos lo t i - leafPos lo t i k = k.val + 1 + degree lo i.val := by
  simp only [sinkPos,leafPos]
  have := k.isLt
  omega

theorem edge_distance (lo : Fin m → Fin n) (t : Nat) (e : Fin m) (j : Fin n)
    (h : lo e ≤ j) :
    sinkPos lo t j - edgePos lo t e =
      (t+1)*(j.val-(lo e).val) + (before lo (j.val+1)-before lo (lo e).val) - serial lo e := by
  have hm := before_mono lo (i := (lo e).val) (j := j.val) h
  have hx := before_mono lo (i := (lo e).val+1) (j := j.val+1) (by omega)
  have hs := serial_lt lo e
  simp only [before_succ] at hx ⊢
  have hh : (t+1)*(lo e).val ≤ (t+1)*j.val := Nat.mul_le_mul_left _ h
  simp only [sinkPos, edgePos, start, Nat.mul_sub]
  omega

theorem edge_distance_bound (lo hi : Fin m → Fin n) (t : Nat) (e : Fin m)
    (h : lo e < hi e) :
    (sinkPos lo t (lo e) - edgePos lo t e) + (sinkPos lo t (hi e) - edgePos lo t e)
      ≤ (t+1)*((hi e).val-(lo e).val) + 2*m := by
  rw [edge_distance lo t e (lo e) (Nat.le_refl _),
      edge_distance lo t e (hi e) (Nat.le_of_lt h)]
  have hl := before_bound lo ((lo e).val+1)
  have hr := before_bound lo ((hi e).val+1)
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  omega

end Audit2012.Forward
