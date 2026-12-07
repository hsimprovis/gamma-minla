import Triples

/-! Summation identities for the triple decomposition. -/
namespace Gamma.Transfer.Counting
open Gamma.Transfer

theorem total_append (f : α → Nat) (l r : List α) :
    total f (l++r) = total f l + total f r := by
  induction l <;> simp_all [total] <;> omega

theorem total_map (f : β → Nat) (g : α → β) (l : List α) :
    total f (l.map g) = total (fun x => f (g x)) l := by
  induction l <;> simp_all [total]

theorem total_swap (f : α → β → Nat) (l : List α) (r : List β) :
    total (fun a => total (f a) r) l = total (fun b => total (fun a => f a b) l) r := by
  induction l with
  | nil => simp only [total, total_const, Nat.mul_zero]
  | cons a l ih => simp only [total, total_add, ih]

theorem total_perm (h : l.Perm r) (f : α → Nat) : total f l = total f r := by
  induction h <;> simp_all [total] <;> omega

def sumN (n : Nat) (f : Nat → Nat) := total f (List.range n)

theorem sumN_succ (n : Nat) (f : Nat → Nat) :
    sumN (n+1) f = sumN n f + f n := by
  simp [sumN, List.range_succ, total_append, total]

theorem sumN_const (n k : Nat) : sumN n (fun _ => k) = n*k := by
  simp [sumN, total_const]

theorem sumN_congr {n : Nat} {f g : Nat → Nat} (e : ∀ i, i<n → f i = g i) :
    sumN n f = sumN n g := total_congr (fun i hi => e i (List.mem_range.mp hi))

theorem sumN_count (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    sumN n (fun i => if p i then 1 else 0) = count p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,sumN_succ,ih]

theorem range_window (lo hi n : Nat) (hb : hi ≤ n) :
    sumN n (fun i => if lo < i ∧ i < hi then 1 else 0) = hi-lo-1 := by
  induction n generalizing hi with
  | zero => simp [sumN,total] at *; omega
  | succ n ih =>
    rw [sumN_succ]
    by_cases h : hi ≤ n
    · rw [ih hi h]; split <;> omega
    · have e : hi = n+1 := by omega
      rw [e]
      have he : sumN n (fun i => if lo<i ∧ i<n+1 then 1 else 0) =
          sumN n (fun i => if lo<i ∧ i<n then 1 else 0) :=
        sumN_congr fun i hi => by split <;> split <;> omega
      rw [he,ih n (by omega)]; split <;> omega

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0
def betweenPt (a w b : Nat) : Nat := bit (a<w ∧ w<b)

theorem twice_before_aux (f : Nat → Nat) (n : Nat)
    (inj : ∀ i j, i<n → j<n → f i = f j → i=j) :
    2*sumN n (fun i => count (fun k => f k < f i) n) = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ := ih (fun i j hi hj => inj i j (by omega) (by omega))
    rw [sumN_succ, count]
    simp only [Nat.lt_irrefl, if_false, Nat.add_zero]
    have ex : sumN n (fun i => count (fun k => f k < f i) (n+1)) =
        sumN n (fun i => count (fun k => f k < f i) n) +
        sumN n (fun i => if f n < f i then 1 else 0) := by
      simp only [count, sumN, total_add]
    rw [ex]
    have hh : sumN n (fun i => if f n < f i then 1 else 0) +
        count (fun i => f i < f n) n = n := by
      rw [← sumN_count]
      unfold sumN
      rw [← total_add]
      calc
        _ = total (fun _ : Nat => 1) (List.range n) := by
          apply total_congr
          intro i hi
          have hn := List.mem_range.mp hi
          have ne : f i ≠ f n := fun e => (by omega : i ≠ n) (inj i n (by omega) (by omega) e)
          split <;> split <;> omega
        _ = n := by simp [total_const]
    cases n with
    | zero => simp at *; omega
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *
      omega

theorem before_after (f : Nat → Nat) (n : Nat) :
    sumN n (fun i => count (fun k => f k < f i) n) =
    sumN n (fun i => count (fun k => f i < f k) n) := by
  simp only [← sumN_count, sumN]
  apply total_swap

/-! Directed length as a functional of the explicit source/middle/sink
lists. Source and sink coordinates are indexed from zero. -/

def ends (f : Frame) (g : Nat → Nat → Nat) : Nat :=
  sumN f.A (fun i => sumN f.A (fun j => g (f.src i) (f.snk j)))

def incident (f : Frame) (v : Entry) (g : Nat → Nat → Nat) : Nat :=
  sumN v.pt.q (fun i => g (f.src i) v.pos) +
  sumN v.pt.j (fun i => g v.pos (f.snk i))

def allEdges (f : Frame) (ms : List Entry) (g : Nat → Nat → Nat) : Nat :=
  ends f g + total (fun v => incident f v g) ms

def stem (f : Frame) (w : Nat) := ends f (fun a b => betweenPt a w b)
def arm (f : Frame) (v : Entry) (w : Nat) := incident f v (fun a b => betweenPt a w b)

theorem stem_eq (f : Frame) (w : Nat) :
    stem f w = before f w f.A * after f w f.A := by
  unfold stem ends betweenPt bit
  have inner (i : Nat) : sumN f.A (fun j => if f.src i < w ∧ w < f.snk j then 1 else 0) =
      (if f.src i < w then 1 else 0) * after f w f.A := by
    by_cases h : f.src i < w
    · simp [h, sumN_count, after]
    · simp [h, sumN_const]
  simp only [inner]
  conv => lhs; arg 2; ext i; rw [Nat.mul_comm]
  simp only [sumN, total_mul, before]
  change after f w f.A * sumN f.A _ = _
  rw [sumN_count]
  exact Nat.mul_comm _ _

theorem arm_eq (f : Frame) (v : Entry) (w : Nat) :
    arm f v w = (if w < v.pos then before f w v.pt.q else 0) +
      (if v.pos < w then after f w v.pt.j else 0) := by
  unfold arm incident betweenPt bit after before
  by_cases h : w < v.pos <;> by_cases k : v.pos < w <;>
    simp [h,k,sumN_const,sumN_count]

theorem arm_bound (f : Frame) (v : Entry) (w : Nat)
    (hq : v.pt.q ≤ f.A) (hj : v.pt.j ≤ f.A) : arm f v w ≤ f.A := by
  rw [arm_eq]
  have h₁ := count_le (p:=fun i => f.src i < w) v.pt.q
  have h₂ := count_le (p:=fun i => w < f.snk i) v.pt.j
  unfold before after
  split <;> split <;> omega

theorem total_bound (l : List α) (g : α → Nat) (k : Nat) (h : ∀ x ∈ l, g x ≤ k) :
    total g l ≤ l.length * k := by
  simpa [total_const] using total_mono (f:=g) (g:=fun _ => k) h

def outer (f : Frame) := (List.range f.A).map f.src ++ (List.range f.A).map f.snk
def one (f : Frame) (v : Entry) := stem f v.pos + total (arm f v) (outer f)

theorem one_bound (f : Frame) (v : Entry)
    (hq : v.pt.q ≤ f.A) (hj : v.pt.j ≤ f.A) :
    one f v ≤ 5*f.A^2 := by
  have h₁ := count_le (p:=fun i => f.src i < v.pos) f.A
  have h₂ := count_le (p:=fun i => v.pos < f.snk i) f.A
  have h₃ := Nat.mul_le_mul h₁ h₂
  have h₄ := total_bound (outer f) (arm f v) f.A (fun w _ => arm_bound f v w hq hj)
  simp only [outer,List.length_append,List.length_map,List.length_range,Nat.add_mul] at h₄
  simp only [one,outer,stem_eq,before,after,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  omega

end Gamma.Transfer.Counting
