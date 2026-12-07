import Main
import Literal
import Pitfalls
import Structure
import Certificate

namespace Audit2012

/-- A generic decision problem on any explicit directed arc list and vertex
    type, with every label from 0 through size-1 used exactly once. -/
def ArcListYes {α : Type} (size : Nat) (as : List (α × α)) (bound : Int) : Prop :=
  ∃ p : α → Nat, (∀ {u v}, p u = p v → u = v) ∧
    (∀ v, p v < size) ∧ (∀ r, r < size → ∃ v, p v = r) ∧
    (∀ u v, (u,v) ∈ as → p u < p v) ∧
    (((as.map fun e => p e.2 - p e.1).sum : Nat) : Int) ≤ bound

/-- The decision equivalence directly on the listed vertices and arcs. -/
theorem explicit_reduction {n m : Nat} (a b : Fin m → Fin n)
    (ordered : ∀ e, (a e).val < (b e).val)
    (unique : ∀ e d, a e = a d → b e = b d → e = d) (c : Int) :
    SourceYes a b c ↔ ArcListYes (Gadget.vertices n (n^4) m).length
      (Gadget.arcs a b (n^4)) (threshold n m c) := by
  rw [corrected_reduction a b ordered unique c]
  unfold TargetYes ArcListYes
  have size : (Gadget.vertices n (n^4) m).length = n*(n^4+1)+m := by
    rw [Gadget.vertex_count, Nat.mul_add, Nat.mul_one, Nat.add_comm n (n*(n^4))]
  simp only [size, Gadget.valid_iff, Gadget.cost_eq, Gadget.arc_mem]
  constructor
  · rintro ⟨p, ⟨inj,fw⟩, bound, onto, cost⟩
    exact ⟨p,inj,bound,onto,fw,cost⟩
  · rintro ⟨p,inj,bound,onto,fw,cost⟩
    exact ⟨p,⟨inj,fw⟩,bound,onto,cost⟩

/-- Use exactly the two-head graph and the published threshold, but substitute
    the signed objective from printed condition (2) in the target decision. -/
def PrintedSignYes (a b : Fin m → Fin n) (t : Nat) (c : Int) : Prop :=
  ∃ p : Node n t m → Nat, Valid a b p ∧ (∀ v, p v < n*(t+1)+m) ∧
    (∀ r, r < n*(t+1)+m → ∃ v, p v = r) ∧ Literal.signedCost a b p ≤ c

theorem printed_sign_failure :
    ¬ SourceYes Literal.low Literal.high 1 ∧
      PrintedSignYes Literal.low Literal.high (3^4) (threshold 3 2 1) := by
  constructor
  · rintro ⟨o, ho⟩
    have same : inputCost Literal.low Literal.high o = Literal.pathCost o := by
      unfold inputCost Literal.pathCost
      apply congrArg (fun g : Fin 2 → Nat => sumF g)
      funext e
      omega
    rw [same] at ho
    have := Literal.path_minimum.1 o
    omega
  · exact ⟨Literal.numbering, Literal.numbering_valid, Literal.numbering_bounded,
      fun r hr => Literal.numbering_onto ⟨r,hr⟩, by rw [Literal.literal_value]; decide⟩

#print axioms corrected_reduction
#print axioms explicit_reduction
#print axioms printed_sign_failure
#print axioms Pitfalls.First.first_shift_facts
#print axioms Pitfalls.Second.second_shift_facts
#print axioms Gadget.valid_iff
#print axioms Gadget.cost_eq
#print axioms Gadget.published_counts
#print axioms Gadget.bipartite
#print axioms Gadget.transitive
#print axioms Certificate.certificate_correct

end Audit2012
