import CapAssembleBase
import CapEmit

namespace Cap.Machine
open Layout Assembly Gamma.Reduction.Binary

theorem assembledComponents (R : Nat) : Components R := by
  have F := front R
  have M := row_front (R:=R) m
  have G := row_front (R:=R) g
  exact ⟨F.mobile, F.guards, F.weighted Query.k (key R), F.unweighted Query.k (key R),
    M.lo (fun x => x.2) (index m), M.hi (fun x => x.2) (index m),
    M.w (fun x => x.2) (index m), M.p (fun x => x.2) (index m),
    G.guardW (fun x => x.2) (index g), G.guardP (fun x => x.2) (index g)⟩

/-- A single fixed program per cap, including the triangle attachment,
all scalar output writes and a common polynomial bound for every
intermediate integer and loop prefix sum. -/
theorem assemble {R : Nat} (hR : 3 ≤ R) :
    ∃ (t : Table) (p : Nat → Nat), Poly p ∧ ∀ {n e : Nat} (P : TwoPage n e) (k : Nat), k ≤ n →
      t.Emits (Input.ofTwoPage P k) (P.attach hR) (k+1) ∧
      t.steps (Input.ofTwoPage P k) ≤ p (n+e) ∧ t.Safe (Input.ofTwoPage P k) (p (n+e)) :=
  (assembledComponents R).assemble hR

end Cap.Machine
