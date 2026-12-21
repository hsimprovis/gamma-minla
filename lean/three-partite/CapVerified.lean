import CapAssemble
import CapCorrect

/-! One fixed reduction for each real cap. Real numbers are represented
by open lower Dedekind cuts. The strict fractional bounds are stated
using finite k-fold realizers, with a positive gap on the lower side. -/
namespace Cap
open Layout Windows Machine Gamma.Schedule Gamma.Reduction.Binary

theorem cap_choice (c : RealTime) (hc : c.lower 2) :
    ∃ R : Nat, 3 ≤ R ∧ c.lower ((2*R : Nat) / ((R-1 : Nat) : Rat)) := by
  obtain ⟨r,hr,hc'⟩ := c.rounded hc
  have h : 2 * (r.den : Int) < r.num := by
    rw [Rat.lt_iff] at hr
    change 2 * (r.den : Int) < r.num * 1 at hr
    omega
  let p := r.num.toNat
  have hp : (p : Int) = r.num := by unfold p; omega
  obtain ⟨a,b⟩ := chooseR_strict p r.den (by omega)
  refine ⟨p+3,a,c.down ?_ hc'⟩
  have eq : (p : Rat) / (r.den : Rat) = r := by
    rw [← Rat.intCast_natCast, hp, ← Rat.intCast_natCast r.den, ← Rat.divInt_eq_div,
        Rat.num_divInt_den]
  have l : (((2*(p+3) : Nat) : Rat) / (((p+3)-1 : Nat) : Rat)) < (p : Rat) / (r.den : Rat) := by
    rw [Rat.div_lt_iff (Rat.natCast_pos.mpr (by omega)), show (p : Rat) / (r.den : Rat) * (((p+3)-1 : Nat) : Rat) = (p : Rat)*(((p+3)-1 : Nat) : Rat) / (r.den : Rat) by grind,
      Rat.lt_div_iff (Rat.natCast_pos.mpr r.den_pos), ← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_lt_natCast.mpr b
  rwa [eq] at l

/-- The real cap and the program are fixed before any graph is given.
The input lists the vertices and edges explicitly and carries a two-page
layout. External hardness of that source problem is the starting point. -/
theorem verified (c : RealTime) (hc : c.lower 2) :
    ∃ (R : Nat) (hR : 3 ≤ R) (t : Table) (b : Nat → Nat), Poly b ∧
    ∀ {n e : Nat} (P : TwoPage n e) (k : Nat), k ≤ n →
      let S := P.attach hR
      let I := Input.ofTwoPage P k
      t.Emits I S (k+1) ∧ t.steps I ≤ b (n+e) ∧ t.Safe I (b (n+e)) ∧
      S.Certified (k+1) ∧ S.order.StrictLower ∧
      (∃ (xs : List S.order.Ext) (j : Nat), 0 < j ∧ S.order.Fold xs j ∧
        c.lower ((xs.length : Rat) / j)) ∧
      (P.HasIS k ↔ S.order.YesReal ones S.weight (S.weighted (k+1))) ∧
      (P.HasIS k ↔ S.order.YesReal S.duration ones (S.unweighted (k+1))) := by
  obtain ⟨R,hR,below⟩ := cap_choice c hc
  obtain ⟨t,b,hb,run⟩ := assemble hR
  refine ⟨R,hR,t,b,hb,?_⟩
  intro n e P k hk
  obtain ⟨out,cost,safe⟩ := run P k hk
  have cert := (P.attach hR).certified (k+1)
  obtain ⟨xs,hx,fold⟩ := cert.dimensions.fractional
  exact ⟨out,cost,safe,cert,cert.dimensions.strict,
    ⟨xs,R-1,by omega,fold,by rwa [hx]⟩,
    (P.attach_iff hR k).trans cert.first,(P.attach_iff hR k).trans cert.second⟩

#print axioms verified
end Cap
