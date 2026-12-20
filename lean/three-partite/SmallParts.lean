import PointScore
import SmallModel
import SmallSize

namespace Gamma.Reduction.Small.Geo
open Gamma.Reduction.Geo
open Gadgets

def cores (n : Nat) := (List.range n).flatMap cs

private theorem separate (is : List Nat) :
    (is.flatMap batch).Perm (is.flatMap cs ++ is.map Tag.localP) := by
  induction is with
  | nil => rfl
  | cons i s ih =>
    have mid : (Tag.localP i :: (s.flatMap cs ++ s.map Tag.localP)).Perm
        (s.flatMap cs ++ Tag.localP i :: s.map Tag.localP) := by
      have h : ([Tag.localP i] ++ s.flatMap cs).Perm (s.flatMap cs ++ [Tag.localP i]) :=
        List.perm_append_comm
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h.append_right (s.map Tag.localP)
    simp only [List.flatMap_cons,batch,List.append_assoc,List.map_cons,List.cons_append,List.nil_append]
    exact ((ih.cons _).trans mid).append_left _

theorem orderedInput (n : Nat) (E : Edges) : (input n E).Perm (cores n ++ auxs n E) := by
  simpa only [input,cores,auxs,List.append_assoc] using (separate (List.range n)).append_right (E.map Tag.edge)

def boxAt (n i : Nat) (a : Tag) :=
  (i*Small.L n ≤ x n a ∧ x n a ≤ i*Small.L n+10) ∧
  ((n-i)*Small.L n ≤ y n a ∧ y n a ≤ (n-i)*Small.L n+10)

theorem coreBox (n i : Nat) (a : Tag) (h : a ∈ cs i) : boxAt n i a := by
  simp [cs] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [boxAt,x,y,dx,dy]

theorem localBox (n i : Nat) : boxAt n i (.localP i) := by simp [boxAt,x,y]

theorem distant (n i j : Nat) (hi : i<n) (hj : j<n) (h : i ≠ j)
    (E : Edges) (r : Tag → Bool) (a b : Tag) (ha : boxAt n i a) (hb : boxAt n j b) :
    costPair n E r a b = 0 := by
  have hstep (u v : Nat) (hh : u<v) : u*Small.L n+10 < v*Small.L n := by
    have hm := Nat.mul_le_mul_right (Small.L n) (show u+1 ≤ v by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    have := spacing n
    omega
  have hd : ¬ comparable ((x n a : Int)-x n b) ((y n a : Int)-y n b) := by
    unfold comparable
    unfold boxAt at ha hb
    rcases Nat.lt_or_ge i j with h'|h'
    · have := hstep i j h'
      have := hstep (n-j) (n-i) (by omega)
      omega
    · have := hstep j i (by omega)
      have := hstep (n-i) (n-j) (by omega)
      omega
  simp [costPair,pairCost,hd]

theorem cornerCast (a : Corner) :
    (dx a : Int)=xoff a ∧ (dy a : Int)=yoff a ∧ (freq a : Int)=count a := by
  cases a <;> decide

theorem withinPair (n i : Nat) (E : Edges) (r : Tag → Bool) (a b : Corner) :
    costPair n E r (.core i a) (.core i b) =
    (Small.M n E : Int)^2 * internalPair a b (r (.core i a)) (r (.core i b)) := by
  have hx : ((x n (.core i a) : Int) - x n (.core i b)) = xoff a - xoff b := by
    simp [x, (cornerCast a).1, (cornerCast b).1]; omega
  have hy : ((y n (.core i a) : Int) - y n (.core i b)) = yoff a - yoff b := by
    simp [y, (cornerCast a).2.1, (cornerCast b).2.1]; omega
  simp only [costPair,hx,hy,mass,internalPair,Int.natCast_mul,(cornerCast a).2.2,(cornerCast b).2.2]
  grind

def coreBill (n : Nat) (E : Edges) (r : Tag → Bool) (i : Nat) :=
  (Small.M n E : Int)^2 * internalEnergy (r (.core i .B)) (r (.core i .D)) (r (.core i .A)) (r (.core i .C))

theorem internalCosts (n : Nat) (E : Edges) (r : Tag → Bool) :
    pairSum (costPair n E r) (cores n) = ss (List.range n) (coreBill n E r) := by
  unfold cores
  rw [ps_flat _ _ _ _ (List.nodup_range (n:=n))]
  · apply ss_ext; intro i _
    simp only [cs,pairSum,ss_cons,ss_nil,withinPair,coreBill,internalEnergy,Int.mul_add]
    omega
  · intro i hi j hj hn a ha b hb
    exact distant n i j (List.mem_range.mp hi) (List.mem_range.mp hj) hn E r a b (coreBox _ _ _ ha) (coreBox _ _ _ hb)

theorem localWithin (n i : Nat) (E : Edges) (r : Tag → Bool) (a : Corner) :
    costPair n E r (.localP i) (.core i a) =
      (Small.h n E i : Int) * (Small.M n E : Int) *
      (count a * pairCost (5-xoff a) (0-yoff a) (r (.localP i)) (r (.core i a))) := by
  have hx : ((x n (.localP i) : Int) - x n (.core i a)) = 5-xoff a := by
    simp [x,(cornerCast a).1]; omega
  have hy : ((y n (.localP i) : Int) - y n (.core i a)) = 0-yoff a := by
    simp [y,(cornerCast a).2.1]; omega
  simp only [costPair,hx,hy,mass,Int.natCast_mul,(cornerCast a).2.2]
  ac_rfl

def Proper (n : Nat) (f : Tag → Bool) (r : Nat → Bool) :=
  ∀ i, i < n → ∀ a, f (.core i a) = color (r i) a

theorem localCore (n i : Nat) (hi : i<n) (E : Edges) (f : Tag → Bool) (r : Nat → Bool)
    (good : Proper n f r) : ss (cores n) (costPair n E f (.localP i)) =
    (Small.h n E i : Int) * (Small.M n E : Int) * Gadgets.probe 5 0 (r i) (f (.localP i)) := by
  rw [cores,ss_flat]
  let p := (Small.h n E i : Int)*(Small.M n E : Int)*Gadgets.probe 5 0 (r i) (f (.localP i))
  have one (s : List Nat) (hs : s.Nodup) :
      ss s (fun j => if j=i then p else 0) = if i ∈ s then p else 0 := by
    induction s with
    | nil => simp
    | cons j s ih =>
      obtain ⟨hj,hh⟩ := List.nodup_cons.mp hs
      rw [ss_cons,ih hh]
      by_cases he : j=i <;> simp_all [Ne.symm]
  calc
    _ = ss (List.range n) (fun j => if j=i then p else 0) := by
      apply ss_ext; intro j hj
      by_cases he : j=i
      · subst j
        simp only [cs,ss_cons,ss_nil,localWithin,good i hi,p,Gadgets.probe,term,Int.mul_add,ite_true]
        omega
      · rw [if_neg he]
        have hz (a : Tag) (ha : a ∈ cs j) : costPair n E f (.localP i) a = 0 :=
          distant _ _ _ hi (List.mem_range.mp hj) (Ne.symm he) _ _ _ _ (localBox _ _) (coreBox _ _ _ ha)
        simpa using ss_ext (cs j) hz
    _ = p := by rw [one _ List.nodup_range,if_pos (List.mem_range.mpr hi)]

def auxEnergy (n : Nat) (E : Edges) (f : Tag → Bool) := pairSum (costPair n E f) (auxs n E)
def auxBill (n : Nat) (E : Edges) (f : Tag → Bool) (t : Tag) := ss (cores n) (costPair n E f t)

theorem partition (n : Nat) (E : Edges) (f : Tag → Bool) :
    price n E f = ss (List.range n) (coreBill n E f) + auxEnergy n E f +
      ss (auxs n E) (auxBill n E f) := by
  rw [price,ps_perm (orderedInput _ _) _ (costSym n E f),ps_app,internalCosts,ss_comm]
  unfold auxBill auxEnergy
  congr 1
  apply ss_ext; intro a _
  apply ss_ext; intro b _
  exact costSym _ _ _ _ _

theorem auxMember (n : Nat) (E : Edges) (t : Tag) (h : t ∈ auxs n E) :
    t ∈ input n E := (orderedInput _ _).mem_iff.mpr (List.mem_append_right _ h)

theorem boundedPair (g : Graph n) (f : Tag → Bool) (a b : Tag)
    (ha : a ∈ input n (pairs g)) (hb : b ∈ input n (pairs g)) :
    costPair n (pairs g) f a b ≤
      (mass n (pairs g) a : Int)*(mass n (pairs g) b : Int)*Small.U n := by
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  obtain ⟨hx,hy⟩ := coordinates g a ha
  obtain ⟨hu,hv⟩ := coordinates g b hb
  unfold pairCost magnitude
  cases f a <;> simp <;> split <;> (try split) <;> omega

theorem aux_limits (g : Graph n) (f : Tag → Bool) : 0 ≤ auxEnergy n (pairs g) f ∧
    auxEnergy n (pairs g) f ≤ (Small.U n : Int)*(Small.P n (pairs g))^2 := by
  let E := pairs g
  let w := costPair n E f
  let m := fun a => (mass n E a : Int)
  let u := (Small.U n : Int)
  have sum (s : List Tag) (hs : ∀ a ∈ s, a ∈ input n E) :
      pairSum w s ≤ u*(ss s m)^2 := by
    induction s with
    | nil => simp [pairSum]
    | cons a s ih =>
      have hs' := fun t ht => hs t (List.mem_cons_of_mem _ ht)
      have ih := ih hs'
      have hh : ss s (w a) ≤ ss s (fun b => (u*m a)*m b) := by
        apply ss_mono; intro b hb
        have := boundedPair g f a b (hs _ (by simp)) (hs' _ hb)
        change w a b ≤ m a * m b * u at this
        simpa only [Int.mul_left_comm,Int.mul_comm,Int.mul_assoc] using this
      rw [ss_mul] at hh
      have nn := Int.mul_nonneg (Int.natCast_nonneg (Small.U n)) (Int.natCast_nonneg (mass n E a))
      have n₂ := ss_nonneg s (fun z _ => Int.natCast_nonneg (mass n E z))
      have n₁ := Int.mul_nonneg nn (Int.natCast_nonneg (mass n E a))
      have n₃ := Int.mul_nonneg nn n₂
      change 0 ≤ u*m a*m a at n₁
      change 0 ≤ u*m a*ss s m at n₃
      rw [pairSum,ss_cons]
      grind
  have natSum (s : List Nat) (h : Nat → Nat) : ss s (fun a => (h a : Int)) = ((s.map h).sum : Nat) := by
    induction s <;> simp_all
  have totalMass : ss (auxs n E) m = (Small.P n E : Int) := by
    unfold auxs
    rw [ss_app,ss_map,ss_map]
    change ss _ (fun i => ((Small.h n E i : Nat) : Int)) + ss E (fun _ => (1:Int)) = _
    simp [natSum,Small.P,Small.H]
  exact ⟨ps_nonneg _ (costNN _ _ _),by
    have h := sum (auxs n E) (auxMember n E)
    rw [totalMass] at h
    exact h⟩

theorem coreNN (n : Nat) (E : Edges) (f : Tag → Bool) (i : Nat) : 0 ≤ coreBill n E f i := by
  have h := ps_nonneg (cs i) (costNN n E f)
  simp only [cs,pairSum,ss_cons,ss_nil,withinPair] at h
  unfold coreBill internalEnergy
  simp only [Int.mul_add]
  omega

theorem belowBad (g : Graph n) (hn : 0<n) (k : Nat) : target n k (pairs g) < 2*(Small.M n (pairs g))^2 := by
  let E := pairs g
  let m := Small.M n E
  let u := Small.U n
  let l := Small.L n
  let p := Small.P n E
  let h := Small.H n E
  let c := (E.map fun (i,j) => choose2 (j-i)).sum
  have he : E.length ≤ p := Nat.le_add_left _ _
  have hh : h ≤ p := Nat.le_add_right _ _
  have hn₁ : n*l ≤ u := Nat.mul_le_mul_right _ (by omega : n ≤ n+2)
  have hu : l ≤ u := by
    have := Nat.mul_le_mul_right l (by omega : 1 ≤ n)
    omega
  have hl : 11 ≤ l := spacing n
  have bound (e : Nat × Nat) (hmem : e ∈ E) : choose2 (e.2-e.1) ≤ n*n := by
    have h := in_pairs g e.1 e.2 hmem
    have hm := Nat.mul_le_mul (show e.2-e.1 ≤ n by omega) (show e.2-e.1-1 ≤ n by omega)
    unfold choose2; omega
  have sum (s : Edges) (hs : ∀ z ∈ s, z ∈ E) :
      (s.map (fun (i,j) => choose2 (j-i))).sum ≤ n*n*s.length := by
    induction s with
    | nil => simp
    | cons t s ih =>
      have hb := bound t (hs _ (by simp))
      have h' := ih (fun z hz => hs _ (by simp [hz]))
      dsimp only at h' ⊢
      simp [Nat.mul_add]; omega
  have hc := sum E (fun _ h => h)
  change c ≤ n*n*E.length at hc
  have ec : l*c ≤ n*u*p := by
    calc
      _ ≤ l*(n*n*E.length) := Nat.mul_le_mul_left _ hc
      _ = n*(n*l)*E.length := by ac_rfl
      _ ≤ n*u*p := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn₁) he
  have pn : 1 ≤ p := by
    have hh₁ : Small.half n * n ≤ h := by change _ ≤ Small.H n (pairs g); rw [Small.H_eq]; omega
    have hg : 0 < Small.half n := by have := Small.L_half n; omega
    have := Nat.mul_pos hg hn
    omega
  have nup : u*p ≤ n*u*p := Nat.mul_le_mul_right _ (by
    have h := Nat.mul_le_mul_right u (by omega : 1 ≤ n)
    omega)
  have pu : 10*p ≤ n*u*p := Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) nup
  have lu : l ≤ n*u*p := by
    have hx := Nat.mul_le_mul_left u pn
    omega
  have unw : 3*(h + l*c) + l ≤ 6*(n*u*p) := by omega
  have hd := Nat.mul_le_mul_left m unw
  have htop : target n k E ≤ 3*m*(h+l*c) + m*l := by
    change 3*m*(h+l*c)+m*l/4-k*(m*l/2) ≤ _
    omega
  have step : target n k E ≤ 6*n*m*u*p := by
    calc
      _ ≤ _ := htop
      _ = m*(3*(h+l*c)+l) := by grind
      _ ≤ _ := hd
      _ = _ := by ac_rfl
  have dom := Small.core_dominance g
  change 6*n*m*u*p + u*p^2 < 2*m^2 at dom
  change target n k E < 2*m^2
  omega

theorem isProper (g : Graph n) (hn : 0<n) (k : Nat) (f : Tag → Bool)
    (ht : price n (pairs g) f ≤ (target n k (pairs g) : Int)) :
    Proper n f (fun i => f (.core i .B)) := by
  let E := pairs g
  let m := (Small.M n E : Int)
  have small : (target n k E : Int) < 2*m^2 := by
    unfold m E
    have h := Int.ofNat_lt.mpr (belowBad g hn k)
    simpa using h
  have hp := partition n E f
  have haux := (aux_limits g f).1
  have hx := ss_nonneg (auxs n E) (fun a _ => ss_nonneg (cores n) (fun t _ => costNN n E f a t))
  change 0 ≤ ss (auxs n E) (auxBill n E f) at hx
  intro i hi
  have ib := ss_ge (List.range n) (coreBill n E f) (fun z _ => coreNN n E f z) (List.mem_range.mpr hi)
  have lo : coreBill n E f i < 2*m^2 := by
    change price n E f ≤ (target n k E : Int) at ht
    change 0 ≤ auxEnergy n E f at haux
    omega
  have good : f (.core i .A) = f (.core i .B) ∧ f (.core i .C) = !f (.core i .B) ∧
      f (.core i .D) = !f (.core i .B) := by
    apply Classical.byContradiction
    intro bad
    have h := internalGap (f (.core i .B)) (f (.core i .D)) (f (.core i .A)) (f (.core i .C))
    rw [if_neg bad] at h
    have mul := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ m^2 by grind)
    change m^2*_ < 2*m^2 at lo
    grind
  intro a
  cases a <;> simp_all [color]

end Gamma.Reduction.Small.Geo
