import Std
namespace Cap
structure Windows (m d : Nat) where
  a : Fin m → Nat
  b : Fin m → Nat
  lt : ∀ i, a i < b i
  bound : ∀ i, b i ≤ d
  sep : ∀ i j, a i = a j ∨ b i = b j → a i = a j ∧ b i = b j
  apart : ∀ i j, a i ≠ b j
abbrev Job (m d : Nat) := Sum (Fin m) (Fin d)
variable {m d : Nat}
namespace Windows
variable (W : Windows m d)
def left : Job m d → Nat
  | .inl i => 2 * W.a i
  | .inr t => 2 * t.val + 1
def right : Job m d → Nat
  | .inl i => 2 * W.b i
  | .inr t => 2 * t.val + 1
def arc (x y : Job m d) := W.right x < W.left y
def inc (x y : Job m d) := x ≠ y ∧ ¬ W.arc x y ∧ ¬ W.arc y x
def cross (i j : Fin m) := W.a i < W.a j ∧ W.a j < W.b i ∧ W.b i < W.b j
structure Ext where
  lt : Job m d → Job m d → Prop
  irrefl : ∀ i, ¬lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ {i j}, i ≠ j → lt i j ∨ lt j i
  extendsArc : ∀ {i j}, W.arc i j → lt i j
open Classical
noncomputable def hits (xs : List W.Ext) (i j : Job m d) : Nat :=
  (xs.map fun e => if e.lt i j then 1 else 0).sum
def Fold (xs : List W.Ext) (k : Nat) := ∀ i j, W.inc i j → k ≤ W.hits xs i j
end Windows
end Cap
