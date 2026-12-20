import MachineFast
import MachineArith
import MachineLists

/-! Bounded iteration gives the index and lookup operations used by the
construction. Dropping past the end keeps the empty tree unchanged. -/
namespace Gamma.Reduction.Machine.Fast
open Binary

variable {A : Type} [Data A]

def headD : Fast (fun z : List A × A => z.1.headD z.2) where
  code := .branch .left (.comp .left .left) .right
  ok := by rintro ⟨_ | ⟨x,xs⟩, d⟩ <;> rfl
  bounded := by
    refine ⟨_, Poly.id.add (Poly.const 5), ?_⟩
    rintro n ⟨_ | ⟨x,xs⟩, d⟩ h
    · exact ⟨show 3 ≤ n+5 by omega, by simp at h ⊢; omega⟩
    · exact ⟨show 5 ≤ n+5 by omega, by simp at h ⊢; omega⟩

private theorem tail_mass (xs : List A) : mass xs.tail ≤ mass xs := by
  cases xs <;> simp <;> omega

private def tailStep : Fast (fun xs : List A => xs.tail) where
  code := .right
  ok xs := by cases xs <;> rfl
  bounded := by
    refine ⟨_, Poly.id.add (Poly.const 1), fun n xs h => ⟨Nat.succ_pos n, ?_⟩⟩
    exact Nat.le_trans (tail_mass xs) (Nat.le_succ_of_le h)

def dropN : Fast (fun z : Nat × List A => z.2.drop z.1) :=
  iterate tailStep List.drop (fun _ => List.drop_zero)
    (fun _ _ => List.tail_drop.symm) Poly.id (by
      intro n i xs h
      suffices mass (xs.drop i) ≤ mass xs by omega
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← List.tail_drop]
        exact Nat.le_trans (tail_mass _) (ih (by omega)))

private def prependPrev (z : Nat × List Nat) :=
  (z.1-1, (z.1-1) :: z.2)

private def descending : Nat → Nat × List Nat → Nat × List Nat
  | 0, z => z
  | i+1, z => prependPrev (descending i z)

private theorem descending_step (i : Nat) (z : Nat × List Nat) :
    descending (i+1) z = descending i (prependPrev z) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg prependPrev ih

private theorem descending_range (n : Nat) (xs : List Nat) :
    descending n (n,xs) = (0, List.range n ++ xs) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [descending_step]
    simp only [prependPrev, Nat.add_sub_cancel, ih, List.range_succ, List.append_assoc,
      List.cons_append, List.nil_append]

private theorem descending_mass (i : Nat) (z : Nat × List Nat) :
    (descending i z).1 ≤ z.1 ∧ mass (descending i z) ≤ mass z + i * (z.1+1) := by
  induction i with
  | zero => simp [descending]
  | succ i ih =>
    have hm : mass (descending i z) = (descending i z).1 + mass (descending i z).2 := rfl
    simp only [descending, prependPrev, mass_pair, mass_cons, mass_nat, Nat.succ_mul]
    omega

private def descend : Fast (fun z : Nat × Nat × List Nat => descending z.1 z.2) :=
  iterate ((predN.comp fst).pair (cons.comp ((predN.comp fst).pair snd)))
    descending (fun _ => rfl) (fun _ _ => rfl)
    (Poly.id.add (Poly.id.mul (Poly.id.add (Poly.const 1)))) (by
      rintro n i ⟨j,xs⟩ h
      simp only [mass_pair, mass_nat] at h
      exact Nat.le_trans (descending_mass i (j,xs)).2
        (Nat.add_le_add (by simp only [mass_pair, mass_nat]; omega)
          (Nat.mul_le_mul (by omega) (by simp; omega))))

def rangeN : Fast (fun n : Nat => List.range n) :=
  (snd.comp (descend.comp (ident.pair (ident.pair (const []))))).congr (by
    intro n
    simp [descending_range])

def lengthN : Fast (fun xs : List A => xs.length) :=
  (fold (const 0) (succN.comp (fst.comp (snd.comp snd)))
    (fun xs (_ : Bool) => xs.length) (fun _ => rfl) (fun _ _ _ => rfl)
    Poly.id (by
      intro n xs z h
      exact Nat.le_trans (len_le xs) (by omega))).comp (ident.pair (const false))

private theorem sum_mass (xs : List Nat) : xs.sum ≤ mass xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.sum_cons, mass_cons, mass_nat]; omega

def sumN : Fast (fun xs : List Nat => xs.sum) :=
  (fold (const 0) (plus.comp (fst.pair (fst.comp (snd.comp snd))))
    (fun xs (_ : Bool) => xs.sum) (fun _ => rfl) (fun _ _ _ => List.sum_cons)
    Poly.id (by
      intro n xs z h
      exact Nat.le_trans (sum_mass xs) (by omega))).comp (ident.pair (const false))

end Gamma.Reduction.Machine.Fast
