import CapUpperGeo
import CapCost

/-! Crossing pairs in a two-page layout and their unscaled coefficients. -/
namespace Cap.Windows
open Gamma.CapEnergy

abbrev Label (n e : Nat) := Sum (Fin n × Nat) (Fin e)

namespace Geo
variable {m d n e R : Nat} {W : Windows m d} {N : Network n e} (G : Geo W N R)

def start (f : Fin e) := G.base (N.edge f).u + (N.edge f).i
def finish (f : Fin e) := G.base (N.edge f).v + (N.edge f).j
def lo : Label n e → Nat
  | .inl (v,t) => 4*(G.base v+t)+1
  | .inr f => 4*G.start f+4
def hi : Label n e → Nat
  | .inl (v,t) => 4*(G.base v+t)+7
  | .inr f => 4*G.finish f+4

def crosses (x y : Label n e) :=
  G.lo x < G.lo y ∧ G.lo y < G.hi x ∧ G.hi x < G.hi y

instance (x y : Label n e) : Decidable (G.crosses x y) := by unfold crosses; infer_instance

def cost (x y : Label n e) : Int := (G.lo y : Int) - G.lo x + G.hi y - G.hi x

def fee (f : Fin e) := 4*(G.finish f - G.start f)

def noise (z : Fin e → Bool) := sum e (fun f => sum e (fun g =>
  if G.crosses (.inr f) (.inr g) ∧ z f = z g then G.cost (.inr f) (.inr g) else 0))

def network : Network n e :=
  { N with edge := fun f => {N.edge f with a := G.fee f, b := G.fee f},
           contact := fun _ _ => 8, noise := G.noise }

def corrected : Geo W G.network R :=
  ⟨G.L, G.pos, G.base, G.page, G.job, G.blocks, G.short, G.long, G.spaced, G.forward,
    G.pages, G.starts, G.ends, G.sides⟩

theorem endpoints (i : Fin m) :
    W.a i = G.lo (G.job i)*G.L ∧ W.b i = G.hi (G.job i)*G.L := by
  cases h : G.job i with
  | inl p => obtain ⟨v,t⟩ := p; exact (G.short _ _ _ h).2
  | inr f => exact G.long _ _ h

theorem cross_iff (i j : Fin m) : W.cross i j ↔ G.crosses (G.job i) (G.job j) := by
  rw [cross, (G.endpoints i).1, (G.endpoints j).1, (G.endpoints i).2, (G.endpoints j).2]
  simp only [Nat.mul_lt_mul_right G.pos, crosses]

theorem coeff_of_one (h : G.L = 1) (i j : Fin m) : W.coeff i j = G.cost (G.job i) (G.job j) := by
  rw [coeff, (G.endpoints i).1, (G.endpoints j).1, (G.endpoints i).2, (G.endpoints j).2, h]
  simp [cost]

private theorem close {v w : Fin n} {t s : Nat} (ht : t ≤ N.last v) (hs : s ≤ N.last w)
    (h : G.base v + t ≤ G.base w + s + 1) (k : G.base w + s ≤ G.base v + t + 1) :
    v = w := by
  by_cases lt : v < w
  · have := G.blocks _ _ lt; omega
  by_cases gt : w < v
  · have := G.blocks _ _ gt; omega
  omega

theorem gap (left : ∀ f, (N.edge f).i ≤ N.last (N.edge f).u) (f : Fin e) :
    G.start f + 2 ≤ G.finish f := by
  unfold start finish
  have := left f
  have := G.blocks _ _ (G.forward f)
  omega

theorem short_short {v w : Fin n} {t s : Nat} (ht : t ≤ N.last v) (hs : s ≤ N.last w) :
    G.crosses (.inl (v,t)) (.inl (w,s)) ↔ v = w ∧ s = t+1 := by
  simp only [crosses, lo, hi]
  constructor
  · intro h
    have eq := G.close ht hs (by omega) (by omega)
    subst w; omega
  · rintro ⟨rfl, rfl⟩; omega

theorem short_long (valid : N.Valid) {v : Fin n} {t : Nat} (ht : t ≤ N.last v) (f : Fin e) :
    G.crosses (.inl (v,t)) (.inr f) ↔ v = (N.edge f).u ∧ t = (N.edge f).i := by
  have hgap := G.gap valid.left f
  simp only [crosses, lo, hi, start] at hgap ⊢
  constructor
  · intro h
    have eq := G.close ht (valid.left f) (by omega) (by omega)
    subst v; omega
  · rintro ⟨rfl, rfl⟩; omega

theorem long_short (valid : N.Valid) {v : Fin n} {t : Nat} (ht : t ≤ N.last v) (f : Fin e) :
    G.crosses (.inr f) (.inl (v,t)) ↔ v = (N.edge f).v ∧ t = (N.edge f).j := by
  have hgap := G.gap valid.left f
  simp only [crosses, lo, hi, finish] at hgap ⊢
  constructor
  · intro h
    have eq := G.close ht (valid.right f) (by omega) (by omega)
    subst v; omega
  · rintro ⟨rfl, rfl⟩; omega

theorem cost_short_short (v : Fin n) (t : Nat) :
    G.cost (.inl (v,t)) (.inl (v,t+1)) = 8 := by simp only [cost, lo, hi]; omega

theorem cost_short_long (valid : N.Valid) (f : Fin e) :
    G.cost (.inl ((N.edge f).u,(N.edge f).i)) (.inr f) = G.fee f := by
  have h := G.gap valid.left f
  simp only [cost, lo, hi, fee, start] at h ⊢
  omega

theorem cost_long_short (valid : N.Valid) (f : Fin e) :
    G.cost (.inr f) (.inl ((N.edge f).v,(N.edge f).j)) = G.fee f := by
  have h := G.gap valid.left f
  simp only [cost, lo, hi, fee, finish] at h ⊢
  omega

end Geo
end Cap.Windows
