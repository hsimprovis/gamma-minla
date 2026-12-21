import CapLayoutNumber
import CapLowerGeo
import CapCrossValid

/-! Two-page inputs with a triangle. All vertices use equally long paths.
The low half of each path hosts incoming ports and the high half hosts
outgoing ports. Within a half, decreasing opposite vertex gives increasing
position. Unused positions need no special treatment. -/
namespace Cap.Layout
open Gamma.CapEnergy
open Windows

structure Source (n e R : Nat) where
  u : Fin e → Fin n
  v : Fin e → Fin n
  page : Fin e → Bool
  forward : ∀ f, u f < v f
  simple : ∀ f g, u f = u g → v f = v g → f = g
  pages : ∀ f g, u f < u g → u g < v f → v f < v g → page f ≠ page g
  wide : 3 ≤ R
  triangle : ∃ f g h, v f = u g ∧ u f = u h ∧ v g = v h

namespace Source
variable {n e R : Nat} (P : Source n e R)

def last (_ : Source n e R) := (2*n)*(2*R)
def base (w : Fin n) := w.val * (P.last + 2)
def D := 4 * (n * (P.last + 2))
def outPort (f : Fin e) := (2*n - 1 - (P.v f).val) * (2*R)
def inPort (f : Fin e) := (n - 1 - (P.u f).val) * (2*R) + 1
def start (f : Fin e) := P.base (P.u f) + P.outPort f
def finish (f : Fin e) := P.base (P.v f) + P.inPort f

/-- The geometric data before assigning the charges via Geo.network. -/
def N : Network n e where
  edge f := ⟨P.u f, P.v f, P.outPort f, P.inPort f, 0, 0⟩
  last _ := P.last
  contact _ _ := 0
  noise _ := 0
  D := P.D

def m := n * ((P.last+1) * P.N.H) + e

theorem positive : 1 ≤ P.D := by
  obtain ⟨f,_⟩ := P.triangle
  have : 0 < n := Nat.zero_lt_of_lt (P.u f).isLt
  exact Nat.mul_pos (by decide) (Nat.mul_pos this (by omega))

theorem blocks (v w : Fin n) (h : v < w) : P.base v + P.last + 2 ≤ P.base w := by
  have := Nat.mul_le_mul_right (P.last+2) (show v.val + 1 ≤ w.val from h)
  rw [Nat.succ_mul] at this
  unfold base
  omega

theorem bound (v : Fin n) {t : Nat} (ht : t ≤ P.last) :
    4 * (P.base v + t) + 7 ≤ P.D := by
  have := Nat.mul_le_mul_right (P.last+2) v.isLt
  rw [Nat.succ_mul] at this
  unfold D base
  omega

private theorem rankGap {a b : Nat} (h : a < b) :
    a*(2*R) + 2*R ≤ b*(2*R) := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem left (f : Fin e) : P.outPort f ≤ P.last := by
  unfold outPort last
  exact Nat.mul_le_mul_right _ (by omega)

theorem right (f : Fin e) : P.inPort f ≤ P.last := by
  have := P.wide
  have := rankGap (R := R) (a := n - 1 - (P.u f).val) (b := 2*n) (by omega)
  unfold inPort last
  omega

theorem mixed (f g : Fin e) : P.inPort f + R ≤ P.outPort g := by
  have := P.wide
  have := rankGap (R := R) (a := n - 1 - (P.u f).val)
    (b := 2*n - 1 - (P.v g).val) (by omega)
  unfold inPort outPort
  omega

theorem outGap {f g : Fin e} (h : P.v g < P.v f) :
    P.outPort f + R ≤ P.outPort g := by
  have := rankGap (R := R) (a := 2*n - 1 - (P.v f).val)
    (b := 2*n - 1 - (P.v g).val) (by omega)
  unfold outPort
  omega

theorem inGap {f g : Fin e} (h : P.u g < P.u f) :
    P.inPort f + R ≤ P.inPort g := by
  have := rankGap (R := R) (a := n - 1 - (P.u f).val)
    (b := n - 1 - (P.u g).val) (by omega)
  unfold inPort
  omega

theorem spaced (w : Fin n) (t s : Nat) (f g : Fin e)
    (a : PortAt P.N w t f) (b : PortAt P.N w s g) (ne : f ≠ g) :
    t + R ≤ s ∨ s + R ≤ t := by
  simp only [PortAt, N] at a b
  rcases a with ⟨hu, rfl⟩ | ⟨hv, rfl⟩ <;> rcases b with ⟨hu',rfl⟩ | ⟨hv',rfl⟩
  · have neq : P.v f ≠ P.v g := fun he => ne (P.simple f g (hu.trans hu'.symm) he)
    by_cases h : P.v f < P.v g
    · exact .inr (P.outGap h)
    exact .inl (P.outGap (by omega))
  · exact .inr (P.mixed _ _)
  · exact .inl (P.mixed _ _)
  · have neq : P.u f ≠ P.u g := fun he => ne (P.simple f g he (hv.trans hv'.symm))
    by_cases h : P.u f < P.u g
    · exact .inr (P.inGap h)
    exact .inl (P.inGap (by omega))

theorem starts (f g : Fin e) (h : P.outPort f < P.outPort g) : P.v g < P.v f := by
  by_cases h' : P.v f < P.v g
  · have := P.outGap h'; omega
  have ne : P.v f ≠ P.v g := by
    intro eq; simp [outPort, eq] at h
  omega

theorem ends (f g : Fin e) (h : P.inPort f < P.inPort g) : P.u g < P.u f := by
  by_cases h' : P.u f < P.u g
  · have := P.inGap h'; omega
  have ne : P.u f ≠ P.u g := by
    intro eq; simp [inPort, eq] at h
  omega

theorem gap (f : Fin e) : P.start f + 2 ≤ P.finish f := by
  have := P.blocks _ _ (P.forward f)
  have := P.left f
  unfold start finish
  omega

theorem big (f : Fin e) : 4*P.finish f + 4 ≤ P.D := by
  have := P.bound (P.v f) (P.right f)
  unfold finish
  omega

theorem sameSlot {v w : Fin n} {t s : Nat}
    (ht : t ≤ P.last) (hs : s ≤ P.last) (eq : P.base v+t = P.base w+s) :
    v = w ∧ t = s := by
  by_cases lt : v < w
  · have := P.blocks v w lt; omega
  by_cases gt : w < v
  · have := P.blocks w v gt; omega
  have : v = w := by omega
  subst w; exact ⟨rfl, by omega⟩

theorem start_inj {f g : Fin e} (eq : P.start f = P.start g) : f = g := by
  obtain ⟨a,b⟩ := P.sameSlot (P.left f) (P.left g) eq
  by_cases he : f = g
  · exact he
  have := P.spaced _ _ _ f g (.inl ⟨a,b⟩) (.inl ⟨rfl,rfl⟩) he
  simp only [N] at this
  have := P.wide
  omega

theorem finish_inj {f g : Fin e} (eq : P.finish f = P.finish g) : f = g := by
  obtain ⟨a,b⟩ := P.sameSlot (P.right f) (P.right g) eq
  by_cases he : f = g
  · exact he
  have := P.spaced _ _ _ f g (.inr ⟨a,b⟩) (.inr ⟨rfl,rfl⟩) he
  simp only [N] at this
  have := P.wide
  omega

theorem apart (f g : Fin e) : P.start f ≠ P.finish g := by
  intro eq
  obtain ⟨_,b⟩ := P.sameSlot (P.left f) (P.right g) eq
  have := P.mixed g f
  have := P.wide
  omega

end Source
end Cap.Layout
