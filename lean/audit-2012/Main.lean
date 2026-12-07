import Decision
import Reverse

namespace Audit2012

/-- Decision equivalence for the reduction in the article, using positive arc
    lengths and one arc from each edge source to each of its two endpoints.
    An ordered endpoint pair per edge, with no repeated pair, presents a
    finite simple undirected graph. The input bound may be any integer. -/
theorem corrected_reduction {n m : Nat} (a b : Fin m → Fin n)
    (ordered : ∀ e, (a e).val < (b e).val)
    (unique : ∀ e d, a e = a d → b e = b d → e = d) (c : Int) :
    SourceYes a b c ↔ TargetYes a b (n^4) (threshold n m c) := by
  have distinct (e : Fin m) : a e ≠ b e := fun eq =>
    (Nat.ne_of_lt (ordered e)) (congrArg Fin.val eq)
  exact ⟨lift_source a b distinct c, decode_using
    (fun lo hi p hv hs he => reverse_bound lo hi p hv hs he) a b ordered unique c⟩

#print axioms corrected_reduction

end Audit2012
