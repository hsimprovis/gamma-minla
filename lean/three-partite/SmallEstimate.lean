import SmallEdge
import SmallParts
import SmallScore

namespace Gamma.Reduction.Small.Geo
open Gamma.Reduction.Geo
open Gadgets

def localModel (n : Nat) (E : Edges) (r : Nat → Bool) (i : Nat) :=
  (Small.h n E i : Int)*(Small.M n E : Int)*(if r i then 2 else 3)

def edgeModel (n : Nat) (E : Edges) (r : Nat → Bool) (p : Nat × Nat) :=
  (Small.M n E : Int)*predictedPrice (Small.L n) (p.2-p.1-1) (fun z => r (p.1+z))

theorem modelParts (n : Nat) (E : Edges) (r : Nat → Bool) : modelSum n E r =
    ss (List.range n) (localModel n E r) + ss E (edgeModel n E r) := rfl

def best (p : Bool → Int) := decide (p true < p false)

theorem min_best (p : Bool → Int) : p (best p) = min (p false) (p true) := by
  unfold best
  by_cases h : p true < p false <;> simp [h] <;> omega

theorem min_bound (p : Bool → Int) (t : Bool) : min (p false) (p true) ≤ p t := by cases t <;> omega

def edgeFun (n : Nat) (r : Nat → Bool) (i j : Nat) :=
  edgePrice (Small.L n) (j-i-1) (fun z => r (i+z))

def assign (n : Nat) (r : Nat → Bool) : Tag → Bool
  | .core i a => color (r i) a
  | .localP i => best (Gadgets.probe 5 0 (r i))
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
    ss E (fun p => auxBill n E f (.edge p)) := by
  rw [partition,noCore _ _ _ _ hf]
  simp only [auxs,ss_app,ss_map,Int.zero_add,Int.add_assoc]

theorem localLower (n i : Nat) (hi : i<n) (E : Edges) (r : Nat → Bool) (f : Tag → Bool)
    (hf : Proper n f r) : localModel n E r i ≤ auxBill n E f (.localP i) := by
  rw [auxBill,localCore _ _ hi _ _ _ hf]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  simpa only [localCost] using min_bound (Gadgets.probe 5 0 (r i)) (f (.localP i))

theorem localExact (n i : Nat) (hi : i<n) (E : Edges) (r : Nat → Bool) :
    auxBill n E (assign n r) (.localP i) = localModel n E r i := by
  rw [auxBill,localCore _ _ hi _ _ _ (assignProper n r)]
  change _ * (Gadgets.probe 5 0 (r i)) (best (Gadgets.probe 5 0 (r i))) = _
  rw [min_best (Gadgets.probe 5 0 (r i)),localCost]; rfl

def tolerance (n : Nat) (E : Edges) := 60*(Small.M n E : Int)*n

theorem edgeBounds (g : Graph n) (p : Nat × Nat) (hp : p ∈ pairs g)
    (r : Nat → Bool) (f : Tag → Bool) (hf : Proper n f r) :
    edgeModel n (pairs g) r p ≤ auxBill n (pairs g) f (.edge p) + tolerance n (pairs g) ∧
    auxBill n (pairs g) (assign n r) (.edge p) ≤ edgeModel n (pairs g) r p + tolerance n (pairs g) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hi,hj⟩ := in_pairs _ _ _ hp
  let M := (Small.M n (pairs g) : Int)
  let L := Small.L n
  let k := j-i-1
  let a := edgeFun n r i j
  let v := predictedPrice L k (fun z => r (i+z))
  have loc (h : Tag → Bool) (hh : Proper n h r) :
      auxBill n (pairs g) h (.edge (i,j)) = M*a (h (.edge (i,j))) := by
    rw [auxBill,cores,ss_flat]
    exact edgeAggregate g i j hp r h hh
  rw [loc _ hf, loc _ (assignProper n r)]
  change M*v ≤ M*a (f (.edge (i,j))) + 60*M*n ∧ M*a (best a) ≤ M*v+60*M*n
  have hw := edgeApproximation (Small.L n) (show 11 ≤ (Small.L n : Int) by exact_mod_cast spacing n) k
    (fun z => r (i+z))
  change magnitude (min (a false) (a true) - v) ≤ 16*((k : Int)+2) at hw
  have hdim : k+2 ≤ n := by unfold k; omega
  have hb := min_bound a (f (.edge (i,j)))
  unfold magnitude at hw
  have e₁ := Int.mul_le_mul_of_nonneg_left
    (show v ≤ a (f (.edge (i,j))) + 60*(n : Int) by omega) (Int.natCast_nonneg (Small.M n (pairs g)))
  have e₂ := Int.mul_le_mul_of_nonneg_left
    (show min (a false) (a true) ≤ v + 60*(n : Int) by omega) (Int.natCast_nonneg (Small.M n (pairs g)))
  change M*v ≤ M * _ at e₁
  change M*min (a false) (a true) ≤ M*_ at e₂
  rw [min_best a]
  grind

theorem error_total (n : Nat) (E : Edges) :
    (Small.epsilon n E : Int) = (E.length : Int)*tolerance n E +
      (Small.U n : Int)*(Small.P n E : Int)^2 := by
  simp only [Small.epsilon,tolerance,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int]
  grind

theorem upper (g : Graph n) (r : Nat → Bool) : ∃ f,
    price n (pairs g) f ≤ modelSum n (pairs g) r + (Small.epsilon n (pairs g) : Int) := by
  let E := pairs g
  let f := assign n r
  have hf := assignProper n r
  refine ⟨f,?_⟩
  have aux := (aux_limits g f).2
  have he := ss_mono E (fun p hp => (edgeBounds g p hp r f hf).2)
  rw [ss_add,ss_const] at he
  have hl := ss_ext (List.range n) (fun i hi => localExact n i (List.mem_range.mp hi) E r)
  change price n E f ≤ _
  rw [bills n E f r hf,hl,modelParts,error_total]
  change auxEnergy n E f ≤ (Small.U n : Int)*(Small.P n E : Int)^2 at aux
  change ss E (fun p => auxBill n E f (.edge p)) ≤ ss E (edgeModel n E r) + E.length*tolerance n E at he
  change _ ≤ ss (List.range n) (localModel n E r) + ss E (edgeModel _ E r) +
      ((E.length : Int)*tolerance n E+(Small.U n : Int)*(Small.P n E : Int)^2)
  omega

theorem lower (g : Graph n) (hn : 0<n) (k : Nat) (f : Tag → Bool)
    (ht : price n (pairs g) f ≤ (target n k (pairs g) : Int)) :
    ∃ r, modelSum n (pairs g) r - (Small.epsilon n (pairs g) : Int) ≤ price n (pairs g) f := by
  let E := pairs g
  let r := fun i => f (.core i .B)
  have hf : Proper n f r := isProper g hn k f ht
  refine ⟨r,?_⟩
  have aux := (aux_limits g f).1
  have he := ss_mono E (fun p hp => (edgeBounds g p hp r f hf).1)
  rw [ss_add,ss_const] at he
  have hl := ss_mono (List.range n) (fun i hi => localLower n i (List.mem_range.mp hi) E r f hf)
  change modelSum n E r - (Small.epsilon n E : Int) ≤ _
  rw [modelParts,error_total,bills n E f r hf]
  change 0 ≤ auxEnergy n E f at aux
  change ss E (edgeModel n E r) ≤ ss E (fun p => auxBill n E f (.edge p)) + E.length*tolerance n E at he
  have hpos := Int.mul_nonneg (Int.natCast_nonneg (Small.U n))
    (show 0 ≤ (Small.P n E : Int)^2 by grind)
  omega

end Gamma.Reduction.Small.Geo
