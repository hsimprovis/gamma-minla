import CapLayout
import CapGuard

/-! The input predicate ignores penalty weights. Explicit arithmetic
polynomials bound the window span, multiplicity and number of mobiles. -/
namespace Cap.Layout
open Gamma.CapEnergy
variable {n e R : Nat}

def pathPoly (x : Nat) := (2*x)*(2*x)
def spanPoly (x : Nat) := 4 * (x * (pathPoly x + 2))
def copyPoly (x : Nat) := 8 * spanPoly x * x^2
def mobilePoly (x : Nat) := x * ((pathPoly x + 1) * copyPoly x) + x

namespace Source
variable (P : Source n e R)

def HasIS (k : Nat) : Prop :=
  ∃ s : List (Fin n), s.Nodup ∧ (∀ f, ¬(P.u f ∈ s ∧ P.v f ∈ s)) ∧ k ≤ s.length

theorem hasIS_iff (k : Nat) : P.HasIS k ↔ Gamma.IS.HasIS P.G.network.edges k := by
  constructor
  · rintro ⟨s,hs,hi,hk⟩
    refine ⟨s,hs,?_,hk⟩
    intro f hf
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
    exact hi g
  · rintro ⟨s,hs,hi,hk⟩
    refine ⟨s,hs,?_,hk⟩
    intro f
    exact hi (P.G.network.edge f).toEdge
      (List.mem_map_of_mem (f := fun g => (P.G.network.edge g).toEdge) (Windows.finMem f))

theorem pathBound : P.last ≤ pathPoly (n+e+R+1) := by
  unfold last pathPoly
  exact Nat.mul_le_mul (by omega) (by omega)

theorem spanBound : P.D ≤ spanPoly (n+e+R+1) :=
  Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (Nat.add_le_add_right P.pathBound 2))

theorem copyBound : P.N.H ≤ copyPoly (n+e+R+1) :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 8 P.spanBound) (Nat.pow_le_pow_left (by omega) 2)

theorem mobileBound : P.m ≤ mobilePoly (n+e+R+1) :=
  Nat.add_le_add (Nat.mul_le_mul (by omega)
    (Nat.mul_le_mul (Nat.add_le_add_right P.pathBound 1) P.copyBound)) (by omega)
end Source

/-- Absolute sum of all guard corrections at a given unary bound. -/
def correctionPoly (m d b : Nat) := m * (b + m*(4*d) + m*(4*d))
def scalePoly (m d b : Nat) := 2*correctionPoly m d b + 8*d*m + 1

def unaryPoly (x : Nat) := 4 * spanPoly x * x + 1
def jobPoly (x : Nat) :=
  mobilePoly x + spanPoly x * scalePoly (mobilePoly x) (spanPoly x) (unaryPoly x)

theorem scaleMono {m d b M D B : Nat} (hm : m ≤ M) (hd : d ≤ D) (hb : b ≤ B) :
    scalePoly m d b ≤ scalePoly M D B := by
  have pair := Nat.mul_le_mul hm (Nat.mul_le_mul_left 4 hd)
  have corr : correctionPoly m d b ≤ correctionPoly M D B :=
    Nat.mul_le_mul hm (Nat.add_le_add (Nat.add_le_add hb pair) pair)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ corr)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hm)) _

end Cap.Layout

namespace Cap.Windows
open Layout
variable {m d b : Nat} (W : Windows m d) (u : Fin m → Int)

private theorem intSumBound (f : Fin m → Int)
    (h : ∀ i, -(b : Int) ≤ f i ∧ f i ≤ (b : Int)) :
    -((m*b : Nat) : Int) ≤ sum m f ∧ sum m f ≤ ((m*b : Nat) : Int) := by
  have a := smono (f := fun _ => -(b : Int)) (g := f) (fun i => (h i).1)
  have c := smono (g := fun _ => (b : Int)) (f := f) (fun i => (h i).2)
  rw [sconst, Int.mul_neg] at a
  rw [sconst] at c
  rw [Int.natCast_mul]
  exact ⟨a,c⟩

theorem linUpper (hu : ∀ i, (u i).natAbs ≤ b) (i : Fin m) :
    (W.lin u i).natAbs ≤ b + m*(4*d) + m*(4*d) := by
  have hf := intSumBound (b := 4*d) (W.first i) (by
    intro j
    have := W.price_bounds i
    have := W.price_bounds j
    have := W.bound i
    have := W.bound j
    have := W.lt i
    have := W.lt j
    unfold first coeff
    repeat' first | omega | split)
  have hs := intSumBound (b := 4*d) (fun j => W.second j i) (by
    intro j
    have := W.bound i
    have := W.bound j
    have := W.lt i
    have := W.lt j
    simp only [second, coeff]
    split <;> omega)
  have := hu i
  unfold lin
  omega

theorem scaleUpper (hu : ∀ i, (u i).natAbs ≤ b) : W.scale u ≤ scalePoly m d b := by
  have aux (is : List (Fin m)) :
      (is.map fun i => (W.lin u i).natAbs).sum ≤ is.length * (b + m*(4*d) + m*(4*d)) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (W.linUpper u hu i)
  have h := aux (List.finRange m)
  rw [List.length_finRange] at h
  unfold scale scalePoly C correctionPoly
  omega

end Cap.Windows
