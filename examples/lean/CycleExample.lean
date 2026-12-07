import Complete

/-!
A concrete four-cycle through the decision reduction. Number the input
vertices consecutively around the cycle, starting at 0. The selected four
output vertices are a square in the source/sink part of the output.
-/

namespace Gamma.Reduction.C4

set_option maxRecDepth 8192

def cycle : Graph 4 := fun u v => decide (u.val % 2 ≠ v.val % 2)
def out (k : Nat) := reduction cycle k

theorem inputEdges : pairs cycle = [(0,1), (0,3), (1,2), (2,3)] := by decide +kernel

theorem yesTwo : independentYes cycle 2 := by
  exact ⟨[0, 2], by decide, by decide, by decide +kernel⟩

private theorem noTriple : ∀ a b c : Fin 4,
    ¬ ([a,b,c].Nodup ∧
      ∀ u ∈ [a,b,c], ∀ v ∈ [a,b,c], u.val < v.val → cycle u v = false) := by
  decide +kernel

theorem noThree : ¬ independentYes cycle 3 := by
  rintro ⟨s, hd, hk, hi⟩
  cases s with
  | nil => simp at hk
  | cons a s =>
    cases s with
    | nil => simp at hk
    | cons b s =>
      cases s with
      | nil => simp at hk
      | cons c s =>
        have hs : [a,b,c].Sublist (a :: b :: c :: s) :=
          .cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))
        exact noTriple a b c ⟨hs.nodup hd, fun u hu v hv => hi u (hs.subset hu) v (hs.subset hv)⟩

theorem decisionTwo : decisionYes (out 2) :=
  (correct 4 2 cycle (by decide) (by decide)).mp yesTwo

theorem decisionThree : ¬ decisionYes (out 3) :=
  fun h => noThree ((correct 4 3 cycle (by decide) (by decide)).mpr h)

theorem outputFamily (k : Nat) : IsGamma (out k).graph ∧ HeightLE3 (out k).graph :=
  reduction_family cycle k

def idZero : Fin (out 2).size := ⟨0, by decide +kernel⟩
def idOne : Fin (out 2).size := ⟨1, by decide +kernel⟩
def idSinkOne : Fin (out 2).size := ⟨3750002, by decide +kernel⟩
def idSinkTwo : Fin (out 2).size := ⟨3750003, by decide +kernel⟩
def idMiddle : Fin (out 2).size := ⟨7500004, by decide +kernel⟩

theorem vertexTypes :
    (out 2).vertex idZero = .source 1 ∧
    (out 2).vertex idOne = .source 2 ∧
    (out 2).vertex idSinkOne = .sink 1 ∧
    (out 2).vertex idSinkTwo = .sink 2 ∧
    (out 2).vertex idMiddle = .middle 3750002 3750002 := by decide +kernel

/-- Square coordinates are source 1, source 2, sink 1, sink 2. -/
def squareVertex (a : Fin 4) : Fin (out 2).size :=
  match a.val with
  | 0 => idZero
  | 1 => idOne
  | 2 => idSinkOne
  | _ => idSinkTwo

theorem squareDistinct : ∀ a b : Fin 4, squareVertex a = squareVertex b → a = b := by
  decide +kernel

/-- All sixteen adjacency entries on four distinct vertices. In cyclic order
    source 1, sink 1, source 2, sink 2 the underlying undirected graph is C4. -/
theorem squareArrows : ∀ a b : Fin 4,
    (out 2).graph (squareVertex a) (squareVertex b) = decide (a.val < 2 ∧ 2 ≤ b.val) := by
  decide +kernel

def graphWithSize (i : Instance) : (n : Nat) × Graph n := ⟨i.size, i.graph⟩

private theorem graphWithSize_eq (i j : Instance) (ha : i.A = j.A)
    (hm : i.middles = j.middles) : graphWithSize i = graphWithSize j := by
  cases i
  cases j
  simp only at ha hm
  subst_vars
  rfl

/-- Only the threshold depends on k. -/
theorem fixedGraph (k : Nat) : graphWithSize (out k) = graphWithSize (out 2) := by
  apply graphWithSize_eq <;> simp only [out, reduction, reduceEdges, transfer]

def HasThreeVertexPath (p : (n : Nat) × Graph n) : Prop :=
  ∃ a m z, a ≠ m ∧ m ≠ z ∧ a ≠ z ∧ Arc p.2 a m ∧ Arc p.2 m z

theorem heightExactlyThree (k : Nat) :
    HeightLE3 (out k).graph ∧
    ∃ a m z, a ≠ m ∧ m ≠ z ∧ a ≠ z ∧ Arc (out k).graph a m ∧ Arc (out k).graph m z := by
  refine ⟨(outputFamily k).2, ?_⟩
  change HasThreeVertexPath (graphWithSize (out k))
  rw [fixedGraph k]
  refine ⟨idZero, idMiddle, idSinkOne, ?_⟩
  decide +kernel

def triple (b : Block) : Nat × Nat × Nat := (b.q,b.j,b.count)

theorem rawProbes :
    ((pairs cycle).map fun e => (Geo.x 4 (.edge e), Geo.y 4 (.edge e))) =
      [(625005,2500004),(1875005,2500004),(1250005,1875004),(1875005,1250004)] ∧
    ((pairs cycle).map fun e => triple (Size.probe 4 e)) =
      [(625006,1249997,1),(1875006,1249997,1),(1250006,1874997,1),(1875006,2499997,1)] := by
  decide +kernel

def probeCopies := 79101826172210039615531963250406000081

theorem outputCounts :
    (out 2).A = 3750002 ∧ (out 2).middles.length = 25 ∧
    (((out 2).middles.drop 21).map triple) =
      [(625006,1249997,probeCopies),(1875006,1249997,probeCopies),
       (1250006,1874997,probeCopies),(1875006,2499997,probeCopies)] := by
  decide +kernel

#print axioms decisionTwo
#print axioms decisionThree
#print axioms squareArrows
#print axioms heightExactlyThree
#print axioms rawProbes
#print axioms outputCounts
end Gamma.Reduction.C4
