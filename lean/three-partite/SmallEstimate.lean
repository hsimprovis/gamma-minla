import SmallParts
import SmallScore

namespace Gamma.Reduction.Small.Geo
open Gamma.Reduction.Geo
open Gadgets (color)
open Balanced

def best (p : Bool → Int) := decide (p true < p false)

theorem min_best (p : Bool → Int) : p (best p) = min (p false) (p true) := by
  unfold best
  by_cases h : p true < p false <;> simp [h] <;> omega

theorem min_bound (p : Bool → Int) (t : Bool) : min (p false) (p true) ≤ p t := by cases t <;> omega

def assign (n : Nat) (r : Nat → Bool) : Tag → Bool
  | .core i a => color (r i) a
  | .localP i => best (Balanced.probe 25 0 (r i))
  | .bonus i => best (Balanced.probe 25 2 (r i))
  | .edge (i,j) => best (edgeFun n r i j)

theorem assignProper (n : Nat) (r : Nat → Bool) : Proper n (assign n r) r := fun _ _ _ => rfl

theorem noCore (n : Nat) (E : Edges) (f : Tag → Bool) (r : Nat → Bool)
    (good : Proper n f r) : ss (List.range n) (coreBill n E f) = 0 := by
  have h (i : Nat) (hi : i ∈ List.range n) : coreBill n E f i = 0 := by
    have hp : internalEnergy (color (r i) .B) (color (r i) .D) (color (r i) .A)
      (color (r i) .C) = 0 := by cases r i <;> decide
    simp only [coreBill, good i (List.mem_range.mp hi), hp, Int.mul_zero]
  simpa using ss_ext _ h

theorem bills (n : Nat) (E : Edges) (f : Tag → Bool) (r : Nat → Bool) (hf : Proper n f r) :
    price n E f = auxEnergy n E f +
    ss (List.range n) (fun i => auxBill n E f (.localP i)) +
    ss (List.range n) (fun i => auxBill n E f (.bonus i)) +
    ss E (fun p => auxBill n E f (.edge p)) := by
  rw [partition,noCore _ _ _ _ hf]
  simp only [auxs,ss_app,ss_map,Int.zero_add,Int.add_assoc]

theorem localLower (n i : Nat) (hi : i<n) (E : Edges) (r : Nat → Bool) (f : Tag → Bool)
    (hf : Proper n f r) : localModel n E r i ≤ auxBill n E f (.localP i) := by
  rw [auxBill,localCore _ _ hi _ _ _ hf]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  simpa only [localCost] using min_bound (Balanced.probe 25 0 (r i)) (f (.localP i))

theorem localExact (n i : Nat) (hi : i<n) (E : Edges) (r : Nat → Bool) :
    auxBill n E (assign n r) (.localP i) = localModel n E r i := by
  rw [auxBill,localCore _ _ hi _ _ _ (assignProper n r)]
  change _ * (Balanced.probe 25 0 (r i)) (best (Balanced.probe 25 0 (r i))) = _
  rw [min_best (Balanced.probe 25 0 (r i)),localCost]; rfl

theorem bonusLower (n i : Nat) (hi : i<n) (E : Edges) (r : Nat → Bool) (f : Tag → Bool)
    (hf : Proper n f r) : bonusModel n E r i ≤ auxBill n E f (.bonus i) := by
  rw [auxBill,bonusCore _ _ hi _ _ _ hf]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  simpa only [bonusCost] using min_bound (Balanced.probe 25 2 (r i)) (f (.bonus i))

theorem bonusExact (n i : Nat) (hi : i<n) (E : Edges) (r : Nat → Bool) :
    auxBill n E (assign n r) (.bonus i) = bonusModel n E r i := by
  rw [auxBill,bonusCore _ _ hi _ _ _ (assignProper n r)]
  change _ * (Balanced.probe 25 2 (r i)) (best (Balanced.probe 25 2 (r i))) = _
  rw [min_best (Balanced.probe 25 2 (r i)),bonusCost]; rfl

theorem edgeBounds (g : Graph n) (p : Nat × Nat) (hp : p ∈ pairs g)
    (r : Nat → Bool) (f : Tag → Bool) (hf : Proper n f r) :
    edgeModel n (pairs g) r p ≤ auxBill n (pairs g) f (.edge p) ∧
    auxBill n (pairs g) (assign n r) (.edge p) = edgeModel n (pairs g) r p := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hi,hj⟩ := in_pairs _ _ _ hp
  let M := (Small.M n (pairs g) : Int)
  let a := edgeFun n r i j
  have loc (h : Tag → Bool) (hh : Proper n h r) :
      auxBill n (pairs g) h (.edge (i,j)) = M*a (h (.edge (i,j))) := by
    rw [auxBill,cores,ss_flat]
    exact edgeAggregate g i j hp r h hh
  rw [loc _ hf, loc _ (assignProper n r),edgeModel,← edgeExact i j n hi hj r]
  change M*min (a false) (a true) ≤ M*a (f (.edge (i,j))) ∧
    M*a (best a) = M*min (a false) (a true)
  exact ⟨Int.mul_le_mul_of_nonneg_left (min_bound _ _) (Int.natCast_nonneg _),
    congrArg (M*·) (min_best a)⟩

theorem upper (g : Graph n) (r : Nat → Bool) : ∃ f,
    price n (pairs g) f ≤ modelSum n (pairs g) r + (Small.epsilon n (pairs g) : Int) := by
  let E := pairs g
  let f := assign n r
  have hf := assignProper n r
  refine ⟨f,?_⟩
  have aux := (aux_limits g f).2
  have he := ss_ext E (fun p hp => (edgeBounds g p hp r f hf).2)
  have hl := ss_ext (List.range n) (fun i hi => localExact n i (List.mem_range.mp hi) E r)
  have hb := ss_ext (List.range n) (fun i hi => bonusExact n i (List.mem_range.mp hi) E r)
  rw [bills n E f r hf, hl, hb, he, modelSum, Small.epsilon,Int.natCast_mul,Int.natCast_mul]
  unfold E at *
  omega

theorem lower (g : Graph n) (hn : 0<n) (hs : (pairs g).length ≤ n) (k : Nat) (f : Tag → Bool)
    (ht : price n (pairs g) f ≤ (target n k (pairs g) : Int)) :
    ∃ r, modelSum n (pairs g) r - (Small.epsilon n (pairs g) : Int) ≤ price n (pairs g) f := by
  let E := pairs g
  let r := fun i => f (.core i .B)
  have hf : Proper n f r := isProper g hn hs k f ht
  refine ⟨r,?_⟩
  have aux := (aux_limits g f).1
  have he := ss_mono E (fun p hp => (edgeBounds g p hp r f hf).1)
  have hl := ss_mono (List.range n) (fun i hi => localLower n i (List.mem_range.mp hi) E r f hf)
  have hb := ss_mono (List.range n) (fun i hi => bonusLower n i (List.mem_range.mp hi) E r f hf)
  rw [modelSum,bills n E f r hf]
  have hpos := Int.natCast_nonneg (Small.epsilon n E)
  unfold E at *
  omega

end Gamma.Reduction.Small.Geo
