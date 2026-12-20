import Reduction

/-! Strict linear extensions and finite multiset certificates for fractional dimension.
An occurrence of an extension counts once. For a k-fold realizer of size t
the ratio is t/k. Clearing denominators gives the standard rational formulation. -/
namespace Gamma.Dim
open Classical
variable {n : Nat}

def dual (g : Graph n) : Graph n := fun i j => g j i

structure Ext (g : Graph n) where
  lt : Fin n → Fin n → Prop
  irrefl : ∀ i, ¬lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ {i j}, i ≠ j → lt i j ∨ lt j i
  arc : ∀ {i j}, Arc g i j → lt i j

def Inc (g : Graph n) (i j : Fin n) := i ≠ j ∧ ¬ Arc g i j ∧ ¬ Arc g j i

variable {g : Graph n}

noncomputable def hits (xs : List (Ext g)) (i j : Fin n) : Nat :=
  (xs.map fun e => if e.lt i j then 1 else 0).sum

@[simp] theorem hits_nil (i j : Fin n) : hits ([] : List (Ext g)) i j = 0 := rfl

theorem hits_cons (x : Ext g) (xs : List (Ext g)) (i j : Fin n) :
    hits (x :: xs) i j = (if x.lt i j then 1 else 0) + hits xs i j := by
  simp [hits]

theorem hits_append (xs ys : List (Ext g)) (i j : Fin n) :
    hits (xs ++ ys) i j = hits xs i j + hits ys i j := by
  simp [hits]

def Fold (xs : List (Ext g)) (k : Nat) := ∀ i j, Inc g i j → k ≤ hits xs i j

def Upper (g : Graph n) := ∃ (xs : List (Ext g)) (k : Nat),
  0 < k ∧ Fold xs k ∧ 3 * xs.length ≤ 8 * k

def Three (g : Graph n) := ∃ xs : List (Ext g), xs.length = 3 ∧ Fold xs 1

def Lower (g : Graph n) := ∀ (xs : List (Ext g)) (k : Nat),
  Fold xs k → 7 * k ≤ 3 * xs.length

def Path3 (g : Graph n) := ∃ i j k, Arc g i j ∧ Arc g j k

end Gamma.Dim
