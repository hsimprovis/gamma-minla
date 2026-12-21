import MachineTime
import RealSchedules
import LinearUpper

/-! Simultaneous decision equivalences for the exact bitstream emitted
by one fixed program. The cost is characterized by the first halt. -/
namespace Gamma.Reduction.Binary
open Machine Schedule

/-- Every valid Independent Set instance is represented by its dense Boolean
matrix and target. The polynomial constants are uniform over all such inputs.
The fractional realizers are properties of the orders, not packet fields. -/
theorem verified_reduction :
    ∃ c d : Nat, ∀ (n k : Nat) (a : Array Bool), 0 < n → k ≤ n → a.size = n*n →
    let x := input n k a
    let g := cells n a
    let I := Spaced.reduce g k
    let h := I.graph
    let v := load h
    let b := bound I
    elapsed n k a ≤ c * (x.length + 1)^d ∧
    (∀ fuel bits, wireRun fuel (start x) = .done bits ↔
      elapsed n k a ≤ fuel ∧ output I = bits) ∧
    (∀ result : Model.Output, (enc result).wire = output I ↔
      result = Model.pack (expected I)) ∧
    I.size = 2*(2*(Small.U (Spaced.N g)+2)) +
      17*(Small.T (Spaced.N g) * total (Small.points (Spaced.N g) (pairs (Spaced.graph g)))) ∧
    I.size ≤ Small.cSize * (1+5*(n+(pairs g).length))^5 ∧
    ((pairs g).length ≤ 2*n → I.size ≤ Small.cSize*15^5*(1+n)^5) ∧
    IsGamma h ∧
    Restricted h ∧ Restricted (Dim.dual h) ∧
    Dim.LinearUpper h ∧ Dim.LinearUpper (Dim.dual h) ∧
    (∀ i, 1 ≤ v i ∧ v i ≤ 2 * I.size - 1) ∧
    b ≤ 2 * I.size^3 ∧
    (independentYes g k ↔ decisionYes I) ∧
    (independentYes g k ↔ yesReal h ones v b) ∧
    (independentYes g k ↔ yesReal (Dim.dual h) v ones b) := by
  obtain ⟨c,d,hc⟩ := polynomial_time
  refine ⟨c,d,fun n k a hn hk ha => ?_⟩
  let g := cells n a
  let G := Spaced.graph g
  let j := Spaced.target g k
  have hp : 5 ≤ Spaced.N g := by unfold Spaced.N Spaced.s; omega
  have ht := Spaced.target_le g hk
  have hs := Spaced.sparse g
  have hd := Spaced.separated g
  obtain ⟨sz, fwd, rev, hv, hb, w, u⟩ := Small.both_real G j hp ht hs hd
  obtain ⟨lf,lr⟩ := Dim.linearUpper (Small.reduction G j).vertex
  have eq := Spaced.correct g k
  exact ⟨hc n k a hk ha, halt_iff n k a, fun o => output_unique o _,
    Spaced.size_exact g k, sz, Spaced.sparse_bound g k, (Small.reduction_family G j).1, fwd, rev, lf, lr, hv, hb,
    eq.trans (Small.correct G j hp ht hs hd), eq.trans w, eq.trans u⟩

#print axioms verified_reduction

end Gamma.Reduction.Binary
