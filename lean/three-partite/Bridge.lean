import Copies
import Transfer
import Gadgets
import Size

/-!
The modules `PointDecision` and `Complete` prove the point-labeling
equivalence and the arrangement bounds used by the composition theorem.
-/
namespace Gamma.Reduction
open Transfer

def point (b : Block) : Point := ⟨b.q, b.j⟩

theorem reflection (n x y u v : Nat) (hy : y ≤ Size.U n) (hv : v ≤ Size.U n)
    (a b : Bool) :
    (penalty (point (Size.node n x y 1)) (point (Size.node n u v 1))
      (if a then .R else .L) (if b then .R else .L) : Int) =
      Gadgets.pairCost ((x:Int) - u) ((y:Int) - v) a b := by
  cases a <;> cases b <;>
    simp [penalty, inversion, point, Size.node, Gadgets.pairCost, Gadgets.comparable,
      Gadgets.magnitude] <;> split <;> split <;> (try split) <;> omega

def points (n : Nat) (E : Edges) :=
  (List.range n).flatMap (Size.core n E) ++ E.map (Size.probe n)

def target (n k : Nat) (E : Edges) : Nat :=
  let M := Size.M n E
  let L := Size.L n
  let C := 3*M*(Size.H n E + L*(E.map (fun (i,j) => choose2 (j-i))).sum)
  C + M*L/4 - k*(M*L/2)

theorem factorization (g : Graph n) (k : Nat) :
    reduction g k = transfer (Size.U n + 2) (target n k (pairs g)) (points n (pairs g)) :=
  rfl

def groups (bs : List Block) : List (Copies.Group Point) :=
  bs.map fun b => ⟨point b, b.count, 0⟩

def W (s : Side) (x y : Point) := penalty x y s s
def D (A : Nat) (bs : List Block) := 5 * total bs * A^2 + 1
def slack (A : Nat) (bs : List Block) := 5*(D A bs * total bs)*A^2
def base (A b : Nat) (bs : List Block) :=
  let i := transfer A b bs
  let arcs := A^2 + (i.middles.map (fun c => (c.q+c.j)*c.count)).sum
  arcs + (A^3-A^2) + D A bs * total bs * A * (2*A^2-A) + pairConstant i.middles

theorem threshold_eq (A b : Nat) (bs : List Block) :
    (transfer A b bs).threshold = base A b bs + (D A bs)^2 * b + slack A bs := rfl

/-- Global assignment bounds for the graph built from replicated groups. -/
def Sandwich (A b : Nat) (bs : List Block) : Prop :=
  let family := (groups bs).map (Copies.scale (D A bs))
  let i := transfer A b bs
  (∀ p, Feasible i.graph p → ∃ t, Copies.counts t = Copies.counts family ∧
    base A b bs + Copies.energy (W .L) (W .R) t ≤ cost i.graph p) ∧
  (∀ t, Copies.counts t = Copies.counts family → ∃ p, Feasible i.graph p ∧
    cost i.graph p ≤ base A b bs + Copies.energy (W .L) (W .R) t + slack A bs)

theorem transfer_of_sandwich (A b : Nat) (bs : List Block) (h : Sandwich A b bs) :
    Copies.attainable (W .L) (W .R) (groups bs) b ↔ decisionYes (transfer A b bs) := by
  let d := D A bs
  have hg : slack A bs < d^2 := Copies.gap _ _
  constructor
  · intro yes
    have ha := (Copies.amplification (W .L) (W .R) (groups bs) b d 0 (by omega)).mpr yes
    obtain ⟨t, ht, hb⟩ := ha
    obtain ⟨p, hp, hi⟩ := h.2 t ht
    refine ⟨p, hp, ?_⟩
    rw [threshold_eq]
    unfold d at hb
    omega
  · rintro ⟨p, hp, hb⟩
    obtain ⟨t, ht, hi⟩ := h.1 p hp
    apply (Copies.amplification (W .L) (W .R) (groups bs) b d (slack A bs) hg).mp
    refine ⟨t, ht, ?_⟩
    rw [threshold_eq] at hb
    unfold d
    omega

/-- Global first-stage obligation for the explicit multiset and threshold. -/
def PointEquivalence : Prop :=
  ∀ (n k : Nat) (g : Graph n), 0 < n → k ≤ n →
    (independentYes g k ↔ Copies.attainable (W .L) (W .R)
      (groups (points n (pairs g))) (target n k (pairs g)))

def ArrangementBounds : Prop :=
  ∀ (n k : Nat) (g : Graph n), 0 < n → k ≤ n →
    Sandwich (Size.U n + 2) (target n k (pairs g)) (points n (pairs g))

/-- Compose the two stages. The module `Complete` supplies both proofs. -/
theorem compose (first : PointEquivalence) (second : ArrangementBounds) : Correct := by
  intro n k g hn hk
  rw [factorization]
  exact (first n k g hn hk).trans (transfer_of_sandwich _ _ _ (second n k g hn hk))

end Gamma.Reduction
