import SmallModel
namespace Gamma.Reduction.Small.Geo
open Gamma.Reduction.Geo
open Gadgets

private def shifted (L : Int) (i j z : Nat) (r : Nat → Bool) (t : Bool) :=
  Gadgets.probe (((j:Int)-(z:Int))*L+5) (((z:Int)-(i:Int))*L+4) (r z) t

private theorem oneRegion (g : Graph n) (i j z : Nat) (hi : i<j) (hj : j<n) (hz : z<n)
    (r : Nat → Bool) (lab : Tag → Bool) (hr : ∀ z<n, ∀ a, lab (.core z a) = color (r z) a) :
    ss (cs z) (costPair n (pairs g) lab (.edge (i,j))) =
      (Small.M n (pairs g):Int)*shifted (Small.L n) i j z r (lab (.edge (i,j))) := by
  have hyi : ((n-i:Nat):Int) = (n:Int)-(i:Int) := by omega
  have hyz : ((n-z:Nat):Int) = (n:Int)-(z:Int) := by omega
  have termEq (a : Corner) :
      costPair n (pairs g) lab (.edge (i,j)) (.core z a) =
      (Small.M n (pairs g):Int)*term (((j:Int)-z)*Small.L n+5) (((z:Int)-i)*Small.L n+4)
        (r z) (lab (.edge (i,j))) a := by
    have ex : ((x n (.edge (i,j)):Int)-x n (.core z a)) =
        ((j:Int)-z)*Small.L n+5-xoff a := by
      cases a <;> simp [x,dx,xoff] <;> grind
    have ey : ((y n (.edge (i,j)):Int)-y n (.core z a)) =
        ((z:Int)-i)*Small.L n+4-yoff a := by
      cases a <;> simp [y,dy,yoff,hyi,hyz] <;> grind
    have ef : ((freq a:Nat):Int) = count a := by cases a <;> rfl
    unfold costPair term
    rw [ex,ey,hr _ hz]
    simp [mass,ef]
    ac_rfl
  simp [cs,termEq,shifted,Gadgets.probe,Int.mul_add,Int.add_assoc]

private theorem exteriorZero (L : Int) (i j z : Nat) (hL : 11 ≤ L) (hi : i<j)
    (ext : z<i ∨ j<z) (r : Nat → Bool) (t : Bool) : shifted L i j z r t = 0 := by
  apply exteriorCost
  have large (x y : Nat) (h : x<y) : 11 ≤ ((y:Int)-x)*L := by
    exact Int.le_trans hL (by simpa using (Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ (y:Int)-x by omega) (show 0 ≤ L by omega)))
  unfold outside
  rcases ext with h | h
  · have hx := large z i h
    have he : ((z:Int)-i)*L = -(((i:Int)-z)*L) := by grind
    exact .inr ⟨by omega,large z j (by omega)⟩
  · have hx := large j z h
    have he : ((j:Int)-z)*L = -(((z:Int)-j)*L) := by grind
    exact .inl ⟨by omega,large i z (by omega)⟩

private theorem succSum (f : Nat → Int) (k : Nat) :
    ss (List.range (k+1)) f = ss (List.range k) f + f k := by
  simp [List.range_succ]

private theorem sumZero {f : Nat → Int} (n : Nat) (h : ∀ i<n, f i = 0) :
    ss (List.range n) f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succSum, ih (fun z hz => h z (by omega)),h n (by omega)];rfl

private theorem rangePrice (L : Int) (i j n : Nat) (hL : 11 ≤ L) (hij : i<j)
    (hjn : j<n) (r : Nat → Bool) (t : Bool) :
    ss (List.range n) (fun z => shifted L i j z r t) =
      edgePrice L (j-i-1) (fun z => r (i+z)) t := by
  let f := fun z => shifted L i j z r t
  let d : Int := (j:Int)-i
  have start : ss (List.range i) f = 0 :=
    sumZero i (fun z h => exteriorZero L i j z hL hij (.inl h) r t)
  have interior (k : Nat) :
      ss (List.range (i+1+k)) f =
      f i + actualInterior L d (fun z => r (i+z)) t k := by
    induction k with
    | zero => simp [actualInterior,succSum,start]
    | succ k ih =>
      rw [Nat.add_succ,succSum,ih,actualInterior]
      have key : f (i+1+k) = Gadgets.probe ((d-(k+1:Nat))*L+5) ((k+1:Nat)*L+4)
          (r (i+(k+1))) t := by
        unfold f shifted d
        rw [show i+1+k=i+(k+1) by omega]
        simp only [Int.natCast_add]
        congr 2 <;> grind
      rw [key];omega
  have tail (N : Nat) : ss (List.range (j+1+N)) f = ss (List.range (j+1)) f := by
    induction N with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ,succSum,ih, show f (j+1+k)=0 from
        exteriorZero L i j _ hL hij (.inr (by omega)) r t]; omega
  change ss (List.range n) f = _
  rw [show n=j+1+(n-(j+1)) by omega,tail,succSum]
  have h := interior (j-i-1)
  rw [show i+1+(j-i-1)=j by omega] at h
  rw [h]
  have e : ((j-i-1:Nat):Int)+1 = d := by unfold d; omega
  have hj : i+(j-i-1+1)=j := by omega
  unfold edgePrice
  simp only [e,Nat.add_zero,hj]
  unfold f shifted d
  simp
  omega

theorem edgeAggregate (g : Graph n) (i j : Nat) (h : (i,j) ∈ pairs g)
    (r : Nat → Bool) (lab : Tag → Bool) (hr : ∀ z<n, ∀ a,lab (.core z a)= color (r z) a) :
    ss (List.range n) (fun z => ss (cs z) (costPair n (pairs g) lab (.edge (i,j)))) =
    (Small.M n (pairs g):Int)*edgePrice (Small.L n) (j-i-1) (fun z => r (i+z)) (lab (.edge (i,j))) := by
  obtain ⟨hi,hj⟩ := in_pairs _ _ _ h
  rw [ss_ext _ (fun z hz => oneRegion g i j z hi hj (List.mem_range.mp hz) r lab hr),ss_mul,
    rangePrice]
  · exact_mod_cast spacing n
  · exact hi
  · exact hj

end Gamma.Reduction.Small.Geo
