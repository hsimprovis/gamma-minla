import MachineDigits
import MachineFast

/-! Resource bounds for iteration over a binary numeral and arithmetic
built from that iterator. All operations act on canonical numerals. -/
namespace Gamma.Reduction.Machine.Fast
open Binary

variable {A : Type} [Data A] {f : A → A}

/-- A recursive call covers the segment of the state sequence starting
at index i and containing j applications of the body. -/
private theorem iter_spec (body : Fast f) (s : Nat → A)
    (step : ∀ i, s (i+1) = f (s i)) (k cost : Nat)
    (hb : ∀ i, i < k → (body.code.eval (enc (s i))).2 ≤ cost)
    (j i : Nat) (h : i+j ≤ k) :
    (iterRun body.code.eval (Tree.num j) (enc (s i))).1 = enc (s (i+j)) ∧
    (iterRun body.code.eval (Tree.num j) (enc (s i))).2 ≤
      j*cost + overhead (Tree.num j) := by
  induction j using num_induction generalizing i with
  | zero => simp [iterRun, overhead]
  | even j hj ih =>
    obtain ⟨l,lt⟩ := ih i (by omega)
    obtain ⟨r,rt⟩ := ih (i+j) (by omega)
    rw [num_even hj]
    simp only [Tree.bit, Bool.false_eq_true, ↓reduceIte, iterRun, overhead, l, r]
    rw [show i+2*j = i+j+j by omega, Nat.two_mul, Nat.add_mul]
    exact ⟨rfl, by omega⟩
  | odd j ih =>
    obtain ⟨l,lt⟩ := ih i (by omega)
    obtain ⟨r,rt⟩ := ih (i+j) (by omega)
    have ht := hb (i+j+j) (by omega)
    rw [num_odd]
    simp only [Tree.bit, ↓reduceIte, iterRun, overhead, l, r, body.ok]
    rw [show i+(2*j+1) = i+j+j+1 by omega, step, Nat.two_mul,
      Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact ⟨rfl, by omega⟩

/-- Iteration preserves polynomial bounds when the state after any
prefix of the run has polynomial mass in the initial mass and count. -/
def iterate (body : Fast f) (g : Nat → A → A) (zero : ∀ x, g 0 x = x)
    (step : ∀ i x, g (i+1) x = f (g i x)) {p : Nat → Nat} (hp : Poly p)
    (bound : ∀ n i x, i + mass x ≤ n → mass (g i x) ≤ p n) :
    Fast (fun x : Nat × A => g x.1 x.2) where
  code := .iter body.code
  ok := by
    rintro ⟨k,x⟩
    obtain ⟨u,_,bu⟩ := body.bounded
    have h := iter_spec body (fun i => g i x) (fun i => step i x) k (u (p (k+mass x)))
      (fun i hi => (bu _ _ (bound (k+mass x) i x (by omega))).1) k 0 (by omega)
    simp only [zero, Nat.zero_add] at h
    exact h.1
  bounded := by
    obtain ⟨u,hu,bu⟩ := body.bounded
    obtain ⟨c,d,hc⟩ := hu.input
    have hv := (Poly.const c).mul ((hp.add (Poly.const 1)).pow d)
    refine ⟨_, ((Poly.id.mul hv).add (((Poly.const 4).mul Poly.id).add (Poly.const 1))).add hp, ?_⟩
    rintro n ⟨k,x⟩ hx
    change k + mass x ≤ n at hx
    have h := iter_spec body (fun i => g i x) (fun i => step i x) k (u (p n))
      (fun i hi => (bu _ _ (bound n i x (by omega))).1) k 0 (by omega)
    simp only [zero, Nat.zero_add] at h
    have ht := Nat.mul_le_mul (show k ≤ n by omega) (hc (p n) (p n) (Nat.le_refl _))
    have ho := overhead_num k
    refine ⟨?_, Nat.le_trans (bound n k x hx) (Nat.le_add_left _ _)⟩
    change (iterRun body.code.eval (Tree.num k) (enc x)).2 ≤ _
    omega

def succN : Fast (fun n : Nat => n+1) where
  code := inc
  ok := inc_ok
  bounded := by
    refine ⟨_, (Poly.const 100).mul (Poly.id.add (Poly.const 1)), fun n x h => ?_⟩
    change x ≤ n at h
    change (inc.eval (Tree.num x)).2 ≤ _ ∧ x+1 ≤ _
    have := inc_time x
    omega

def predN : Fast (fun n : Nat => n-1) where
  code := dec
  ok := dec_ok
  bounded := by
    refine ⟨_, (Poly.const 100).mul (Poly.id.add (Poly.const 1)), fun n x h => ?_⟩
    change x ≤ n at h
    change (dec.eval (Tree.num x)).2 ≤ _ ∧ x-1 ≤ _
    have := dec_time x
    omega

def half : Fast (fun n : Nat => n/2) where
  code := .right
  ok := num_half
  bounded := by
    refine ⟨_, Poly.id.add (Poly.const 1), fun n x h => ?_⟩
    change x ≤ n at h
    change 1 ≤ _ ∧ x/2 ≤ _
    omega

def plus : Fast (fun x : Nat × Nat => x.1 + x.2) :=
  iterate succN (fun i x => i + x) Nat.zero_add (fun i x => by dsimp; omega)
    Poly.id (fun _ _ _ h => h)

def minus : Fast (fun x : Nat × Nat => x.1 - x.2) :=
  (iterate predN (fun i x => x - i) (fun x => rfl) (fun i x => by dsimp; omega)
    Poly.id (fun n i x h => by simp only [mass_nat] at *; omega)).comp (snd.pair fst)

/-- Add the fixed multiplier to the accumulator once per iteration. -/
def times : Fast (fun x : Nat × Nat => x.1 * x.2) :=
  let addFixed := (plus.comp (snd.pair fst)).pair snd
  let run := iterate addFixed (fun i x => (x.1 + i*x.2,x.2))
    (fun x => by simp) (fun i x => by simp [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm])
    (Poly.id.add (Poly.id.mul Poly.id)) (fun n i x h => by
      change i + (x.1 + x.2) ≤ n at h
      change x.1 + i*x.2 + x.2 ≤ n + n*n
      have := Nat.mul_le_mul (show i ≤ n by omega) (show x.2 ≤ n by omega)
      omega)
  (fst.comp (run.comp (fst.pair ((const 0).pair snd)))).congr (fun x => Nat.zero_add _)

def isZero : Fast (fun n : Nat => decide (n = 0)) where
  code := .branch .id .nil (.pair .nil .nil)
  ok n := by
    change (Code.eval _ (Tree.num n)).1 = Tree.bit _
    by_cases h : n = 0
    · subst n
      rw [num_zero]
      rfl
    · rw [num_pos h, decide_eq_false h]
      rfl
  bounded := by
    refine ⟨_, Poly.const 5, fun n x h => ?_⟩
    change (Code.eval _ (Tree.num x)).2 ≤ 5 ∧ 1 ≤ 5
    cases Tree.num x <;> simp [Code.eval]

def leNat : Fast (fun x : Nat × Nat => decide (x.1 ≤ x.2)) :=
  (isZero.comp minus).congr (fun x => by simp [Nat.sub_eq_zero_iff_le])

def ltNat : Fast (fun x : Nat × Nat => decide (x.1 < x.2)) :=
  leNat.comp ((succN.comp fst).pair snd)

def eqNat : Fast (fun x : Nat × Nat => decide (x.1 = x.2)) :=
  (cond leNat (leNat.comp (snd.pair fst)) (const false)).congr (fun x => by
    by_cases h : x.1 ≤ x.2
    · simp [h, show (x.2 ≤ x.1) = (x.1 = x.2) by apply propext; omega]
    · simp [h, show x.1 ≠ x.2 by omega])

def minNat : Fast (fun x : Nat × Nat => min x.1 x.2) :=
  (cond leNat fst snd).congr (fun x => by simp [Nat.min_def])

end Gamma.Reduction.Machine.Fast
