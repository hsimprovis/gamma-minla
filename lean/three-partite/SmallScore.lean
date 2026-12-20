import SmallEdge
namespace Gamma.Reduction.Small
open Gamma.Reduction.Geo

namespace Geo

def localModel (n : Nat) (E : Edges) (r : Nat → Bool) (i : Nat) :=
  (Small.h n E i : Int)*(Small.M n E : Int)*(if r i then 4 else 5)

def bonusModel (n : Nat) (E : Edges) (r : Nat → Bool) (i : Nat) :=
  (Small.bonus n E i : Int)*(Small.M n E : Int)*(if r i then 4 else 2)

def edgeModel (n : Nat) (E : Edges) (r : Nat → Bool) (p : Nat × Nat) :=
  (Small.M n E : Int)*net n r p

private theorem credits (n : Nat) (E : Edges) (r : Nat → Bool) (i : Nat) :
    ss E (fun e => credit r e i) = if r i then 2*(Small.bonus n E i:Int) else 0 := by
  induction E with
  | nil => simp [Small.bonus]
  | cons a E ih =>
    rw [ss_cons,ih]
    cases h : r i <;> simp [credit,h,Small.bonus] <;> omega

private theorem cancel (n : Nat) (E : Edges) (r : Nat → Bool) :
    ss (List.range n) (bonusModel n E r) + ss E (edgeModel n E r) =
      2*(Small.M n E:Int)*(Small.G n E:Int) + ss E (fun e => (Small.M n E:Int)*gross r e) := by
  let m := (Small.M n E:Int)
  have edge : ss E (edgeModel n E r) +
      m*ss E (fun e => ss (List.range n) (credit r e)) =
      ss E (fun e => m*gross r e) := by
    rw [← ss_mul,← ss_add]
    apply ss_ext
    intro a _
    change m * (gross r a - _) + m*_ = _
    rw [← Int.mul_add, Int.sub_add_cancel]
  have site (i : Nat) :
      bonusModel n E r i = 2*m*(Small.bonus n E i:Int) +
        m*ss E (fun e => credit r e i) := by
    rw [credits n]
    unfold bonusModel m
    cases r i <;> simp <;> grind
  have total (xs : List Nat) : ss xs (fun i => (Small.bonus n E i:Int)) =
      ((xs.map (Small.bonus n E)).sum:Int) := by
    induction xs <;> simp_all only [ss_nil,ss_cons,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Int.natCast_add,Int.natCast_zero]
  rw [ss_ext (List.range n) (fun i _ => site i),ss_add,ss_mul,ss_mul,total,
    ss_comm (List.range n) E (fun i e => credit r e i)]
  change 2*m*(Small.G n E:Int) + m*_ + _ = 2*m*(Small.G n E:Int) + ss E (fun e => m*gross r e)
  rw [← edge,Int.add_assoc,Int.add_comm (m*_)]

end Geo

def modelSum (n : Nat) (E : Edges) (r : Nat → Bool) : Int :=
  ss (List.range n) (Geo.localModel n E r) + ss (List.range n) (Geo.bonusModel n E r) +
    ss E (Geo.edgeModel n E r)

private theorem locals (t : List (Fin n)) (r : Nat → Bool) (f : Fin n → Nat) (M : Int) :
    (t.map (fun i => (f i:Int)*M*(if r i.val then 4 else 5))).sum =
      5*M*((t.map f).sum:Int) - M*(((t.filter (fun i => r i.val)).map f).sum:Int) := by
  induction t with
  | nil => simp
  | cons a t ih => cases h : r a.val <;> simp [h, ih] <;> grind


private theorem edgesModel (g : Graph n) (E : List (IS.Edge n)) (he : ∀ e ∈ E, e ∈ weighted g)
    (r : Nat → Bool) (M : Int) :
    ss E (fun e => M * Geo.gross r (e.u.val,e.v.val)) =
    M*((E.map (fun e => Small.price (e.u.val,e.v.val))).sum:Int) +
    M*32*((frontWeight E (select n r):Int)+(IS.penalty E (select n r):Int)) := by
  induction E with
  | nil => simp [frontWeight, IS.penalty]
  | cons e es ih =>
    obtain ⟨_, _, hw⟩ := (weighted_spec g e).mp (he e (by simp))
    have ht := ih (fun v hv => he v (by simp [hv]))
    rw [ss_cons,ht]
    unfold frontWeight IS.penalty
    cases hu : r e.u.val <;> cases hv : r e.v.val <;>
      simp [Geo.gross,IS.Internal, hw, hu, hv] <;> grind

def scaledScore (es : List (IS.Edge n)) (s : List (Fin n)) : Int :=
  (unit n:Int) * (s.length:Int) - 2 * (IS.penalty es s:Int)

private theorem selected_sum (g : Graph n) (s : List (Fin n)) (hd : s.Nodup) :
    (s.map (fun v => Small.h n (pairs g) v.val)).sum =
      half n * s.length + 32 * frontWeight (weighted g) s := by
  have sum : (s.map (fun v => Small.h n (pairs g) v.val)).sum =
      (s.map (copies (weighted g) 16)).sum + (half n - 16) * s.length := by
    clear hd
    induction s with
    | nil => simp
    | cons v s ih =>
      rw [List.map_cons, List.sum_cons, h_eq_copies, ih, List.map_cons, List.sum_cons,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  have hu : 16 + (half n - 16) = half n := by unfold half unit; omega
  rw [sum, copies_sum _ _ s hd]
  have he := congrArg (· * s.length) hu
  simp only [Nat.add_mul] at he
  omega

theorem modelSum_eq (g : Graph n) (r : Nat → Bool) :
    modelSum n (pairs g) r = (Small.base n (pairs g):Int) -
      (Small.M n (pairs g):Int)*16*scaledScore (weighted g) (select n r) := by
  let E := pairs g
  let M := Small.M n E
  let s := select n r
  let f := fun v : Fin n => Small.h n E v.val
  have hr : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp [Fin.cast]
  have hl := locals (List.finRange n) r f M
  have ht : ((List.finRange n).map f).sum = Small.H n E := by
    simp only [Small.H, ← hr, List.map_map]; rfl
  have he := edgesModel g (weighted g) (fun _ he => he) r M
  have h1 : ss E (fun e => (M:Int)*Geo.gross r e) =
      ss (weighted g) (fun e => (M:Int)*Geo.gross r (e.u.val,e.v.val)) := by
    simp only [E, ← weighted_pairs g, ss_map]
  have h2 : (E.map Small.price).sum =
        ((weighted g).map (fun e => Small.price (e.u.val,e.v.val))).sum := by
    simp only [E, ← weighted_pairs g, List.map_map]; rfl
  have h3 : ss (List.range n) (Geo.localModel n E r) =
        ((List.finRange n).map (fun i => (f i:Int)*(M:Int)*(if r i.val then 4 else 5))).sum := by
    simp only [← hr, ss_map]; rfl
  unfold modelSum
  rw [Int.add_assoc,Geo.cancel,h3, hl, ht, h1, he]
  unfold scaledScore Small.base
  rw [h2]
  change (5:Int)*(M:Int)*(Small.H n E:Int) - (M:Int)*((s.map f).sum:Int) + _ = _
  rw [show (s.map f).sum = _ from selected_sum g s ((nodup_vertices n).filter _)]
  simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int, Small.half]
  unfold M E s
  grind

theorem target_int (g : Graph n) (k : Nat) (hk : k ≤ n) :
    (target n k (pairs g):Int) = (Small.base n (pairs g):Int) -
        (Small.M n (pairs g):Int)*(Small.half n:Int)*k +
        (Small.M n (pairs g):Int)*(Small.quarter n:Int) := by
  have h := Small.threshold_nonnegative g k hk
  unfold target
  rw [Int.ofNat_sub (by omega)]
  simp only [Int.natCast_mul, Int.natCast_add]
  grind

end Gamma.Reduction.Small
