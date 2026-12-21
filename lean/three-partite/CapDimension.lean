import CapUpperProof
import CapLowerGeo
import CapLayoutEnum
import CapGuard

/-!
Scaling all mobile endpoints by a positive guard-block size preserves
crossings and all port incidences. Thus both dimension bounds hold on
the actual instance including every individual guard.
-/
namespace Cap.Windows
open Gamma.CapEnergy
variable {m d n e R last : Nat} (W : Windows m d)

theorem cross_scaled (u : Fin m → Int) (i j : Fin m) :
    (W.scaled u).cross i j ↔ W.cross i j := by
  simp only [scaled, cross, Nat.mul_lt_mul_right (W.positive u)]

/-- The two fractional bounds and the exact ordinary dimension, in
terms of finite lists of extensions with repetition. -/
structure Band (R : Nat) : Prop where
  strict : W.StrictLower
  fractional : ∃ xs : List W.Ext, xs.length = 2*R ∧ W.Fold xs (R-1)
  three : ∃ xs : List W.Ext, xs.length = 3 ∧ W.Fold xs 1
  minimal : ∀ xs : List W.Ext, W.Fold xs 1 → 3 ≤ xs.length

theorem minimal_of_strict (hs : W.StrictLower) (xs : List W.Ext)
    (hf : W.Fold xs 1) : 3 ≤ xs.length := by
  obtain ⟨c, _, h⟩ := hs
  have := h xs 1 hf
  by_cases small : xs.length ≤ 2
  · have := Nat.mul_le_mul_left c small; omega
  · omega

namespace Geo
variable {W : Windows m d} {N : Network n e} (G : Geo W N R)

/-- All fields except the scale are unchanged. -/
def rescale (u : Fin m → Int) : Geo (W.scaled u) N R where
  L := G.L * W.scale u
  pos := Nat.mul_pos G.pos (W.positive u)
  base := G.base
  page := G.page
  job := G.job
  blocks := G.blocks
  short := by
    intro i v t hi
    obtain ⟨ht,ha,hb⟩ := G.short i v t hi
    simp only [scaled, ha, hb, Nat.mul_assoc, ht, and_self]
  long := by
    intro i f hi
    obtain ⟨ha,hb⟩ := G.long i f hi
    simp only [scaled, ha, hb, Nat.mul_assoc, and_self]
  spaced := G.spaced
  forward := G.forward
  pages := G.pages
  starts := G.starts
  ends := G.ends
  sides := G.sides

def rescaleEnum (u : Fin m → Int) (E : G.Enumeration last) :
    (G.rescale u).Enumeration last :=
  ⟨E.short, E.long, E.uniform, E.job_short, E.job_long, E.short_inj,
    E.long_inj, E.covered, E.sum_eq⟩

theorem band (valid : N.Valid) (hR : 3 ≤ R) (E : G.Enumeration last)
    (ht : Triangle N) : W.Band R := by
  have pos : 0 < N.H :=
    Nat.mul_pos (Nat.mul_pos (by decide) valid.pos) (Nat.pow_pos (by omega))
  have hs : ∀ v t, t ≤ N.last v → ∃ i, G.job i = .inl (v,t) := by
    intro v t h
    rw [E.uniform] at h
    exact ⟨_, E.job_short v ⟨t,by omega⟩ ⟨0,pos⟩⟩
  have hl : ∀ f, ∃ i, G.job i = .inr f := fun f => ⟨_, E.job_long f⟩
  have lower := W.strictLower (G.nonBipartite_of_triangle valid hs hl ht)
  obtain ⟨frac, three⟩ := G.upper valid hR
  exact ⟨lower, frac, three, W.minimal_of_strict lower⟩

theorem scaled_band (u : Fin m → Int) (valid : N.Valid) (hR : 3 ≤ R)
    (E : G.Enumeration last) (ht : Triangle N) : (W.scaled u).Band R :=
  (G.rescale u).band valid hR (G.rescaleEnum u E) ht

end Geo

/-- For a fixed rational cap p/q above 2, R = p+3 even gives strict
slack. All comparisons are cleared of denominators. -/
theorem chooseR_strict (p q : Nat) (hc : 2*q < p) :
    3 ≤ p+3 ∧ (2*(p+3))*q < p*((p+3)-1) := by
  have h := Nat.mul_le_mul_right (p+3) (show 2*q+1 ≤ p by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2, Nat.mul_comm q (p+3)] at h
  rw [Nat.mul_assoc 2, Nat.mul_sub, Nat.mul_one]
  omega

theorem chooseR (p q : Nat) (hc : 2*q < p) :
    ∃ R, 3 ≤ R ∧ (2*R)*q ≤ p*(R-1) :=
  ⟨p+3, (chooseR_strict p q hc).1, Nat.le_of_lt (chooseR_strict p q hc).2⟩

theorem Band.below {W : Windows m d} {p q : Nat} (b : W.Band R)
    (hR : 3 ≤ R) (hc : (2*R)*q ≤ p*(R-1)) :
    ∃ (xs : List W.Ext) (k : Nat), 0 < k ∧ W.Fold xs k ∧ xs.length*q ≤ p*k := by
  obtain ⟨xs,len,h⟩ := b.fractional
  exact ⟨xs,R-1,by omega,h,by rwa [len]⟩

end Cap.Windows
