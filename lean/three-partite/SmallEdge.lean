import SmallModel
import BalancedEdge
namespace Gamma.Reduction.Small.Geo
open Gamma.Reduction.Geo
open Gadgets (Corner color count)
open Balanced

private theorem oneRegion (g : Graph n) (i j z : Nat) (hi : i<j) (hj : j<n) (hz : z<n)
    (r : Nat → Bool) (lab : Tag → Bool) (hr : ∀ z<n, ∀ a, lab (.core z a) = color (r z) a) :
    ss (cs z) (costPair n (pairs g) lab (.edge (i,j))) =
      (Small.M n (pairs g):Int)*shifted i j z r (lab (.edge (i,j))) := by
  have hyi : ((n-i:Nat):Int) = (n:Int)-(i:Int) := by omega
  have hyz : ((n-z:Nat):Int) = (n:Int)-(z:Int) := by omega
  have termEq (a : Corner) :
      costPair n (pairs g) lab (.edge (i,j)) (.core z a) =
      (Small.M n (pairs g):Int)*term (((j:Int)-z)*32+16) (((z:Int)-i)*32+5)
        (r z) (lab (.edge (i,j))) a := by
    have ex : ((x n (.edge (i,j)):Int)-x n (.core z a)) =
        ((j:Int)-z)*32+16-xoff a := by
      cases a <;> simp [x,dx,xoff,Small.L] <;> grind
    have ey : ((y n (.edge (i,j)):Int)-y n (.core z a)) =
        ((z:Int)-i)*32+5-yoff a := by
      cases a <;> simp [y,dy,yoff,hyi,hyz,Small.L] <;> grind
    have ef : ((freq a:Nat):Int) = count a := by cases a <;> rfl
    unfold costPair term
    rw [ex,ey,hr _ hz]
    simp [mass,ef]
    ac_rfl
  simp [cs,termEq,shifted,Balanced.probe,Int.mul_add,Int.add_assoc]


def credit (r : Nat → Bool) (e : Nat × Nat) (z : Nat) : Int :=
  if r z then 2*(rebate z e:Int) else 0

def gross (r : Nat → Bool) (e : Nat × Nat) : Int :=
  (Small.price e:Int) + 32 *
    (((if r e.1 then e.2-e.1 else 0 : Nat):Int) +
      ((if r e.1 && r e.2 then e.2-e.1 else 0 : Nat):Int))

def net (n : Nat) (r : Nat → Bool) (e : Nat × Nat) :=
  gross r e - ss (List.range n) (credit r e)

def edgeFun (n : Nat) (r : Nat → Bool) (i j : Nat) (t : Bool) :=
  ss (List.range n) (fun z => shifted i j z r t)

private def corrected (r : Nat → Bool) (i j : Nat) (t : Bool) (z : Nat) :=
  shifted i j z r t + credit r (i,j) z

private theorem exteriorZero (i j z : Nat) (hi : i<j)
    (ext : z<i ∨ j<z) (r : Nat → Bool) (t : Bool) : corrected r i j t z = 0 := by
  have hc : rebate z (i,j) = 0 := by simp only [rebate]; grind
  have hx : shifted i j z r t = 0 := by
    apply exteriorCost
    omega
  simp [corrected,hx,credit,hc]

private theorem succSum (f : Nat → Int) (k : Nat) :
    ss (List.range (k+1)) f = ss (List.range k) f + f k := by
  simp [List.range_succ]

private theorem sumZero {f : Nat → Int} (n : Nat) (h : ∀ i<n, f i = 0) :
    ss (List.range n) f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succSum, ih (fun z hz => h z (by omega)),h n (by omega)];rfl


private theorem rangePrice (i j n : Nat) (hij : i<j)
    (hjn : j<n) (r : Nat → Bool) (t : Bool) :
    edgeFun n r i j t + ss (List.range n) (credit r (i,j)) =
      corrected r i j t i + inside (j-i:Nat) (j-i-1:Nat) t + corrected r i j t j := by
  let f := corrected r i j t
  have start : ss (List.range i) f = 0 :=
    sumZero i (fun z h => exteriorZero i j z hij (.inl h) r t)
  have interior (k : Nat) (hk : i+k<j) :
      ss (List.range (i+1+k)) f = f i + inside (j-i:Nat) k t := by
    induction k with
    | zero => simp [inside,succSum,start]
    | succ k ih =>
      rw [Nat.add_succ,succSum,ih (by omega),Int.natCast_succ,← inside_step,← Int.add_assoc]
      congr 1
      have he : rebate (i+1+k) (i,j) = 9 := by
        simp only [rebate]; grind
      unfold f corrected shifted credit
      rw [he]
      have hx : ((j:Int)-(i+1+k:Nat))*32 = (((j-i:Nat):Int)-(k+1))*32 := by omega
      have hy : (((i+1+k:Nat):Int)-i)*32 = ((k:Int)+1)*32 := by omega
      rw [hx,hy]
      exact interiorCost _ _ (by omega) (by omega) _ _
  have tail (N : Nat) : ss (List.range (j+1+N)) f = ss (List.range (j+1)) f := by
    induction N with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ,succSum,ih, show f (j+1+k)=0 from
        exteriorZero i j _ hij (.inr (by omega)) r t]; omega
  rw [edgeFun,← ss_add]
  change ss (List.range n) f = _
  rw [show n=j+1+(n-(j+1)) by omega,tail,succSum]
  have h := interior (j-i-1) (by omega)
  rw [show i+1+(j-i-1)=j by omega] at h
  rw [h]

theorem edgeExact (i j n : Nat) (hij : i<j) (hjn : j<n) (r : Nat → Bool) :
    min (edgeFun n r i j false) (edgeFun n r i j true) = net n r (i,j) := by
  have h (t : Bool) := rangePrice i j n hij hjn r t
  have hx : ((j:Int)-i)*32 = ((j-i:Nat):Int)*32 := by omega
  have hp : 31 ≤ ((j-i:Nat):Int)*32 := by omega
  have hne : i ≠ j := by omega
  have eq (t : Bool) :
      edgeFun n r i j t + ss (List.range n) (credit r (i,j)) =
      (if t = r i then (if t then 2*(((j-i:Nat):Int)*32-11) else 4) else 0) +
      (if r i then 2*((4*(j-i-1)+13:Nat):Int) else 0) +
      (96*(choose2 (j-i):Int) + (if t then 10 else 2)*((j-i-1:Nat):Int)) +
      ((if t = r j then (if t then 14 else ((j-i:Nat):Int)*32-2)
        else (if t then 24 else 2*(((j-i:Nat):Int)*32-6))) +
        (if r j then 10 else 0)) := by
    rw [h,inside_end _ (by omega)]
    simp only [corrected,shifted,Int.sub_self, Int.zero_mul, Int.zero_add,hx,
      firstCost _ hp,lastCost _ hp,credit,rebate,if_neg hne]
    rfl
  have el := eq false
  have er := eq true
  unfold net gross Small.price
  cases hi : r i <;> cases hj : r j <;> simp [hi,hj] at el er ⊢ <;> omega

theorem edgeAggregate (g : Graph n) (i j : Nat) (h : (i,j) ∈ pairs g)
    (r : Nat → Bool) (lab : Tag → Bool) (hr : ∀ z<n, ∀ a,lab (.core z a)= color (r z) a) :
    ss (List.range n) (fun z => ss (cs z) (costPair n (pairs g) lab (.edge (i,j)))) =
    (Small.M n (pairs g):Int)*edgeFun n r i j (lab (.edge (i,j))) := by
  obtain ⟨hi,hj⟩ := in_pairs _ _ _ h
  rw [ss_ext _ (fun z hz => oneRegion g i j z hi hj (List.mem_range.mp hz) r lab hr),ss_mul]
  rfl

end Gamma.Reduction.Small.Geo
