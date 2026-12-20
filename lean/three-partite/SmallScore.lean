import PointScore
import SmallData
namespace Gamma.Reduction.Small

def modelSum (n : Nat) (E : Edges) (r : Nat → Bool) : Int :=
  ((List.range n).map (fun i => (Small.h n E i : Int) * (Small.M n E : Int) *
    (if r i then 2 else 3))).sum +
  (E.map (fun (i,j) => (Small.M n E : Int) * Gadgets.predictedPrice (Small.L n)
    (j-i-1) (fun z => r (i+z)))).sum

private theorem price (L i j : Nat) (hij : i < j) (r : Nat → Bool) :
    Gadgets.predictedPrice L (j-i-1) (fun z => r (i+z)) =
      3*(L:Int)*(choose2 (j-i):Int) + (L:Int) *
      (((if r i then j-i else 0 : Nat):Int) +
        ((if r i && r j then j-i else 0 : Nat):Int)) := by
  have h : j-i-1+1 = j-i := by omega
  have hj : i+(j-i-1+1) = j := by omega
  have hx : ((j-i-1:Nat):Int)+1 = ((j-i:Nat):Int) := by omega
  have c := congrArg (Int.ofNat) (choose2_double (j-i))
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.cast_ofNat_Int] at c
  have e : 3*(L:Int)*(↑(j-i-1:Nat):Int)*((j-i:Nat):Int) = 2*(3*L*(choose2 (j-i):Int)) := by
    grind
  unfold Gadgets.predictedPrice
  simp only [hx, hj, Nat.add_zero, e]
  cases hr : r i <;> cases hs : r j <;> simp [Int.mul_comm ((j-i:Nat):Int)] <;> grind

private theorem locals (t : List (Fin n)) (r : Nat → Bool) (f : Fin n → Nat) (M : Int) :
    (t.map (fun i => (f i:Int)*M*(if r i.val then 2 else 3))).sum =
      3*M*((t.map f).sum:Int) - M*(((t.filter (fun i => r i.val)).map f).sum:Int) := by
  induction t with
  | nil => simp
  | cons a t ih => cases h : r a.val <;> simp [h, ih] <;> grind

private theorem edgesModel (g : Graph n) (E : List (IS.Edge n)) (he : ∀ e ∈ E, e ∈ weighted g)
    (r : Nat → Bool) (L : Nat) (M : Int) :
    (E.map (fun e => M * Gadgets.predictedPrice L (e.v.val-e.u.val-1)
        (fun z => r (e.u.val+z)))).sum =
    3*M*L*((E.map (fun e => choose2 (e.v.val-e.u.val))).sum:Int) +
    M*L*((frontWeight E (select n r):Int)+(IS.penalty E (select n r):Int)) := by
  induction E with
  | nil => simp [frontWeight, IS.penalty]
  | cons e es ih =>
    obtain ⟨hlt, _, hw⟩ := (weighted_spec g e).mp (he e (by simp))
    have ht := ih (fun v hv => he v (by simp [hv]))
    simp only [List.map_cons, List.sum_cons, price L _ _ hlt]
    rw [ht]
    unfold frontWeight IS.penalty
    cases hu : r e.u.val <;> cases hv : r e.v.val <;>
      simp [IS.Internal, hw, hu, hv] <;> grind

theorem modelSum_eq (g : Graph n) (r : Nat → Bool) :
    modelSum n (pairs g) r = (Small.base n (pairs g):Int) -
      (Small.M n (pairs g):Int)*(Small.half n:Int)*IS.score (weighted g) (select n r) := by
  let E := pairs g
  let M := Small.M n E
  let L := Small.L n
  let s := select n r
  let f := fun v : Fin n => Small.h n E v.val
  have hr : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp [Fin.cast]
  have hf : f = copies (weighted g) (Small.half n) := by
    funext v
    rw [copies_pairs, ← Small.L_half]
    unfold f Small.h E
    congr 3
    apply List.map_congr_left
    rintro ⟨a,j⟩ _
    by_cases hh : a = v.val <;> simp [hh]
  have hl := locals (List.finRange n) r f M
  have ht : ((List.finRange n).map f).sum = Small.H n E := by
    simp only [Small.H, ← hr, List.map_map]; rfl
  have he := edgesModel g (weighted g) (fun _ he => he) r L M
  have h1 : (E.map (fun (i,j) => (M:Int)*Gadgets.predictedPrice L (j-i-1) (fun z => r (i+z)))).sum =
      ((weighted g).map (fun e => (M:Int)*Gadgets.predictedPrice L (e.v.val-e.u.val-1)
        (fun z => r (e.u.val+z)))).sum := by
    simp only [E, ← weighted_pairs g, List.map_map]; rfl
  have h2 : (E.map (fun (i,j) => choose2 (j-i))).sum =
        ((weighted g).map (fun e => choose2 (e.v.val-e.u.val))).sum := by
    simp only [E, ← weighted_pairs g, List.map_map]; rfl
  have h3 : ((List.range n).map (fun i => (Small.h n E i:Int)*(M:Int)*(if r i then 2 else 3))).sum =
        ((List.finRange n).map (fun i => (f i:Int)*(M:Int)*(if r i.val then 2 else 3))).sum := by
    simp only [← hr, List.map_map]; rfl
  change _ = _
  unfold modelSum
  rw [h3, hl, ht, h1, he]
  rw [← rounded_score (weighted g) (Small.half n) (Small.base n E) (M:Int) s
    ((nodup_vertices n).filter _)]
  unfold rounded Small.base
  rw [h2]
  change (3:Int)*(M:Int)*(Small.H n E:Int) - (M:Int)*((s.map f).sum:Int) + _ = _
  rw [hf]
  have hL : (L:Int) = 2*(Small.half n:Int) := by rw [show L = 2 * Small.half n from Small.L_half n]; simp
  simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]
  change (3:Int)*M*↑(Small.H n E) - (M:Int)*_ + (3*(M:Int)*L*_ + (M:Int)*L*_) = 3*(M:Int)*(_+(L:Int)*_) - (M:Int)*_ + (M:Int)*(2*(Small.half n:Int))*_
  grind

theorem target_int (g : Graph n) (k : Nat) (hk : k ≤ n) :
    (target n k (pairs g):Int) = (Small.base n (pairs g):Int) -
        (Small.M n (pairs g):Int)*(Small.half n:Int)*k +
        (Small.M n (pairs g):Int)*(Small.quarter n:Int) := by
  let M := Small.M n (pairs g)
  have h₂ : M * Small.L n / 2 = M * Small.half n := by
    rw [Small.L_half, ← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]; omega
  have h₄ : M * Small.L n / 4 = M * Small.quarter n := by
    rw [(Small.dividers n).1, ← Nat.mul_assoc, Nat.mul_comm M 4, Nat.mul_assoc]; omega
  have h := Small.threshold_nonnegative g k hk
  change k * (M * Small.L n / 2) ≤ _ at h
  change (((Small.base n (pairs g) + M * Small.L n / 4 - k*(M * Small.L n/2)):Nat):Int) = _
  rw [h₂] at h
  rw [h₂, h₄, Int.ofNat_sub (by omega)]
  simp only [Int.natCast_mul, Int.natCast_add]
  grind

end Gamma.Reduction.Small
