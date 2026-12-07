import Std

/-!
# Pair terms in the height-three reduction

Source and sink indices start at zero. A point with coordinates (q, j)
has the first q sources and the first j sinks as neighbors. The lemmas
concern the two-middle part of the arc-length triple count.
-/

namespace Gamma.Transfer

structure Point where
  q : Nat
  j : Nat
  deriving DecidableEq

def ordinary (A : Nat) (x : Point) : Prop :=
  0 < x.q ∧ x.q < A ∧ 0 < x.j ∧ x.j < A

def center (A : Nat) : Point := ⟨A,A⟩

def shared (x y : Point) : Nat := min x.q y.q + min x.j y.j

inductive Side where
  | L | R
  deriving DecidableEq

open Side

def inversion (x y : Point) : Prop :=
  (x.q < y.q ∧ x.j > y.j) ∨ (x.q > y.q ∧ x.j < y.j)
  deriving Decidable

def penalty (x y : Point) (a b : Side) : Nat :=
  if inversion x y then
    match a, b with
    | L, L => (x.j - y.j) + (y.j - x.j)
    | R, R => (x.q - y.q) + (y.q - x.q)
    | _, _ => 0
  else 0

theorem penalty_symm (x y : Point) (a b : Side) :
    penalty x y a b = penalty y x b a := by
  have h : inversion y x ↔ inversion x y := by unfold inversion; omega
  cases a <;> cases b <;> simp [penalty, h, Nat.add_comm]

theorem penalty_bound {x y : Point} (hx : ordinary A x) (hy : ordinary A y)
    (a b : Side) : penalty x y a b ≤ A := by
  unfold ordinary at hx hy
  cases a <;> cases b <;> unfold penalty <;> split <;> simp_all <;> omega

/-- Count the indices below k satisfying a predicate. -/
def count (p : Nat → Prop) [DecidablePred p] : Nat → Nat
  | 0 => 0
  | k+1 => count p k + if p k then 1 else 0

variable {p r : Nat → Prop} [DecidablePred p] [DecidablePred r]

theorem count_le (k : Nat) : count p k ≤ k := by
  induction k with
  | zero => simp [count]
  | succ k ih => rw [count]; split <;> omega

theorem count_mono {d k : Nat} (h : d ≤ k) : count p d ≤ count p k := by
  induction k with
  | zero => have : d=0 := by omega
            simp [this]
  | succ k ih =>
    by_cases e : d=k+1
    · simp [e]
    · have hh := ih (by omega)
      rw [count]; split <;> omega

theorem count_implies {k : Nat} (h : ∀ i, i < k → p i → r i) :
    count p k ≤ count r k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    have hh := ih (fun i hi => h i (by omega))
    have step := h k (by omega)
    rw [count, count]
    split <;> split <;> first | omega | contradiction | grind

theorem count_all {k : Nat} (h : ∀ i, i < k → p i) : count p k = k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    have hh := ih (fun i hi => h i (by omega))
    have step := h k (by omega)
    simp [count, hh, step]

theorem count_prefix {q k : Nat} (h : ∀ i, i < q → p i) :
    min q k ≤ count p k := by
  have h₁ : count p (min q k) = min q k := count_all (fun i hi => h i (by omega))
  have h₂ := count_mono (p:=p) (d:=min q k) (k:=k) (by omega)
  omega

theorem count_locked {q k A : Nat} (h : ∀ i, i < q → p i)
    (locked : count p A = q) (hk : k ≤ A) : count p k = min q k := by
  have h₁ := count_prefix (k:=k) h
  have h₂ := count_mono (p:=p) hk
  have h₃ := count_le (p:=p) k
  omega

structure Frame where
  A : Nat
  src : Nat → Nat
  snk : Nat → Nat
  separated : ∀ i j, i < A → j < A → src i < snk j

variable (f : Frame)

def legalAt (x : Point) (v : Nat) : Prop :=
  (∀ i, i < x.q → f.src i < v) ∧ (∀ i, i < x.j → v < f.snk i)

def before (v k : Nat) : Nat := count (fun i => f.src i < v) k
def after (v k : Nat) : Nat := count (fun i => v < f.snk i) k

def locked (x : Point) (v : Nat) : Side → Prop
  | L => before f v f.A = x.q
  | R => after f v f.A = x.j

/-- For v earlier than u, count triples whose two middles are x at v and y at u. -/
def pairCount (x y : Point) (v u : Nat) : Nat :=
  before f v y.q + after f u x.j

variable {f} {x y : Point} {v u : Nat}

theorem pair_lower (hv : legalAt f x v) (hu : legalAt f y u) :
    shared x y ≤ pairCount f x y v u := by
  have h₁ := count_prefix (k:=y.q) hv.1
  have h₂ := count_prefix (k:=x.j) hu.2
  unfold pairCount before after shared
  omega

theorem left_all_sinks (h : before f v f.A < f.A) (i : Nat) (hi : i < f.A) :
    v < f.snk i := by
  apply Classical.byContradiction
  intro he
  have e : before f v f.A = f.A := count_all (fun j hj => by
    have := f.separated j i hj hi
    omega)
  omega

theorem right_all_sources (h : after f v f.A < f.A) (i : Nat) (hi : i < f.A) :
    f.src i < v := by
  apply Classical.byContradiction
  intro he
  have e : after f v f.A = f.A := count_all (fun j hj => by
    have := f.separated i j hi hj
    omega)
  omega

theorem left_before_right (h : before f v f.A < f.A) (k : after f u f.A < f.A) :
    v < u := by
  apply Classical.byContradiction
  intro he
  have e : before f v f.A = f.A := count_all (fun i hi => by
    have := right_all_sources k i hi
    omega)
  omega

theorem free_center_bonus (hx : ordinary f.A x) (hv : legalAt f x v)
    (hz : legalAt f (center f.A) u)
    (hl : ¬ locked f x v L) (hr : ¬ locked f x v R) :
    shared x (center f.A) + 1 ≤
      if v < u then pairCount f x (center f.A) v u
      else pairCount f (center f.A) x u v := by
  unfold ordinary at hx
  have h₁ := count_prefix (k:=f.A) hv.1
  have h₂ := count_prefix (k:=f.A) hv.2
  have h₃ : before f u x.q = x.q :=
    count_all (fun i hi => hz.1 i (by simp [center]; omega))
  have h₄ : after f u x.j = x.j :=
    count_all (fun i hi => hz.2 i (by simp [center]; omega))
  simp only [locked, before, after] at hl hr h₃ h₄
  simp only [pairCount, shared, center, before, after]
  split <;> omega

/-- The gap order for ties gives the minimum possible pair term. -/
def tieOrder (x y : Point) : Side → Side → Prop
  | L, L => x.q = y.q → x.j ≤ y.j
  | R, R => x.j = y.j → y.q ≤ x.q
  | _, _ => True

theorem locked_pair (hx : ordinary f.A x) (hy : ordinary f.A y)
    (hv : legalAt f x v) (hu : legalAt f y u) (hvu : v < u)
    (h₁ : locked f x v a) (h₂ : locked f y u b) :
    shared x y + penalty x y a b ≤ pairCount f x y v u ∧
    (tieOrder x y a b → shared x y + penalty x y a b = pairCount f x y v u) := by
  unfold ordinary at hx hy
  cases a <;> cases b <;> simp only [locked] at h₁ h₂
  case L.L =>
    have h : before f v f.A ≤ before f u f.A :=
      count_implies (fun i _ hi => by omega)
    have hq : before f v y.q = min x.q y.q := count_locked hv.1 h₁ (by omega)
    have hj : after f u x.j = x.j :=
      count_all (fun i hi => left_all_sinks (f:=f) (v:=u) (by omega) i (by omega))
    simp only [pairCount, shared, penalty, tieOrder, hq, hj, inversion]
    split <;> omega
  case R.R =>
    have h : after f u f.A ≤ after f v f.A :=
      count_implies (fun i _ hi => by omega)
    have hj : after f u x.j = min y.j x.j := count_locked hu.2 h₂ (by omega)
    have hq : before f v y.q = y.q :=
      count_all (fun i hi => right_all_sources (f:=f) (v:=v) (by omega) i (by omega))
    simp only [pairCount, shared, penalty, tieOrder, hq, hj, inversion]
    split <;> omega
  case L.R =>
    have hq : before f v y.q = min x.q y.q := count_locked hv.1 h₁ (by omega)
    have hj : after f u x.j = min y.j x.j := count_locked hu.2 h₂ (by omega)
    simp [pairCount, shared, penalty, hq, hj, Nat.min_comm]
  case R.L =>
    have contra := left_before_right (f:=f) (v:=u) (u:=v) (by omega) (by omega)
    omega

theorem locked_center_exact (hx : ordinary f.A x) (hl : locked f x v a)
    (hz : legalAt f (center f.A) u) :
    shared x (center f.A) =
      if v < u then pairCount f x (center f.A) v u
      else pairCount f (center f.A) x u v := by
  unfold ordinary at hx
  have hq : before f u x.q = x.q :=
    count_all (fun i hi => hz.1 i (by simp [center]; omega))
  have hj : after f u x.j = x.j :=
    count_all (fun i hi => hz.2 i (by simp [center]; omega))
  cases a <;> simp only [locked] at hl
  case L =>
    have h : v < u := by
      apply Classical.byContradiction
      intro he
      have e : before f v f.A = f.A := count_all (fun i hi => by
        have := hz.1 i hi
        omega)
      omega
    simp only [if_pos h, pairCount, shared, center, hl, hj]
    omega
  case R =>
    have h : ¬ v < u := by
      intro he
      have e : after f v f.A = f.A := count_all (fun i hi => by
        have := hz.2 i hi
        omega)
      omega
    simp only [if_neg h, pairCount, shared, center, hl, hq]
    omega

/-- A grid whose slots have width H. Only the order of coordinates matters. -/
def coord (H block off : Nat) : Nat := block * H + off

theorem coord_earlier {H i j s t : Nat} (hi : i < j) (hs : s < H) :
    coord H i s < coord H j t := by
  have := Nat.mul_le_mul_right H (show i+1 ≤ j by omega)
  simp only [Nat.add_mul, Nat.one_mul] at this
  unfold coord
  omega

def grid (A H : Nat) (h : 0 < H) : Frame where
  A := A
  src i := coord H (i+1) 0
  snk i := coord H (2*A+2-i) 0
  separated i j hi hj := coord_earlier (by omega) h

def gap (A : Nat) (x : Point) : Side → Nat
  | L => x.q
  | R => 2*A+2-x.j

theorem count_exact {A q : Nat} (hq : q ≤ A)
    (e : ∀ i, i < A → (p i ↔ i < q)) : count p A = q := by
  induction A generalizing q with
  | zero => simp [count]; omega
  | succ A ih =>
    by_cases h : q=A+1
    · subst q
      exact count_all (fun i hi => (e i hi).2 hi)
    · have hh := ih (q:=q) (by omega) (fun i hi => e i (by omega))
      have hn : ¬ p A := by
        intro hp
        have := (e A (by omega)).1 hp
        omega
      simp [count, hh, hn]

theorem canonical_center {A H d : Nat} (h : 0 < H) (hd : d < H) :
    legalAt (grid A H h) (center A) (coord H (A+1) d) := by
  simp only [legalAt, grid, center]
  exact ⟨fun i hi => coord_earlier (by omega) h,
    fun i hi => coord_earlier (by omega) hd⟩

theorem canonical_point (hx : ordinary A x) (a : Side)
    (h : 0 < H) (h₀ : 0 < d) (h₁ : d < H) :
    let f := grid A H h
    let v := coord H (gap A x a) d
    legalAt f x v ∧ locked f x v a := by
  unfold ordinary at hx
  have early (i b : Nat) (he : i ≤ b) : coord H i 0 < coord H b d := by
    have := Nat.mul_le_mul_right H he
    unfold coord
    omega
  cases a <;> simp only [gap, locked, legalAt, before, after, grid]
  case L =>
    refine ⟨⟨fun i hi => early _ _ (by omega),
              fun i hi => coord_earlier (by omega) h₁⟩, ?_⟩
    apply count_exact (by omega)
    intro i hi
    constructor
    · intro hp
      apply Classical.byContradiction
      intro he
      have := coord_earlier (j:=i+1) (i:=x.q) (t:=0) (by omega) h₁
      omega
    · intro hp
      exact early _ _ (by omega)
  case R =>
    refine ⟨⟨fun i hi => early _ _ (by omega),
              fun i hi => coord_earlier (by omega) h₁⟩, ?_⟩
    apply count_exact (by omega)
    intro i hi
    constructor
    · intro hp
      apply Classical.byContradiction
      intro he
      have := early (2*A+2-i) (2*A+2-x.j) (by omega)
      omega
    · intro hp
      exact coord_earlier (by omega) h₁

/-- Rank with a serial number for duplicates. An arbitrary sufficiently
    large slot width can accommodate all these offsets. -/
def priority (A : Nat) (x : Point) : Side → Nat
  | L => x.j
  | R => A-x.q

def offset (A M : Nat) (x : Point) (a : Side) (serial : Nat) : Nat :=
  coord M (priority A x a) serial + 1

def place (A H M : Nat) (x : Point) (a : Side) (serial : Nat) : Nat :=
  coord H (gap A x a) (offset A M x a serial)

theorem canonical_pair {A H M i j : Nat} (h : 0 < H)
    (hx : ordinary A x) (hy : ordinary A y)
    (hj : j < M)
    (h₁ : offset A M x a i < H) (h₂ : offset A M y b j < H)
    (ord : place A H M x a i < place A H M y b j) :
    shared x y + penalty x y a b =
      pairCount (grid A H h) x y (place A H M x a i) (place A H M y b j) := by
  have hv := canonical_point hx a h (by unfold offset; omega) h₁
  have hu := canonical_point hy b h (by unfold offset; omega) h₂
  apply (locked_pair (f:=grid A H h) hx hy hv.1 hu.1 ord hv.2 hu.2).2
  have pr : gap A x a = gap A y b → priority A x a ≤ priority A y b := by
    intro e
    apply Classical.byContradiction
    intro contra
    have ht := coord_earlier (t:=i) (show priority A y b < priority A x a by omega) hj
    unfold place at ord
    rw [e] at ord
    unfold coord offset at ord
    omega
  cases a <;> cases b <;> simp only [ordinary, tieOrder, priority, gap] at * <;> omega

#print axioms locked_pair
#print axioms free_center_bonus
#print axioms canonical_pair

end Gamma.Transfer
