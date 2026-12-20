import PointScore
import SmallModel
import SmallSize

namespace Gamma.Reduction.Small.Geo
open Gamma.Reduction.Geo
open Gadgets (Corner color count pairCost comparable magnitude)
open Balanced

def cores (n : Nat) := (List.range n).flatMap cs

private theorem slide (a b : List Tag) (c : List Tag) :
    (a ++ (b ++ c)).Perm (b ++ (a ++ c)) := by
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=a) (l₂:=b)).append_right c

private theorem separate (is : List Nat) :
    (is.flatMap batch).Perm (is.flatMap cs ++ (is.map Tag.localP ++ is.map Tag.bonus)) := by
  induction is with
  | nil => rfl
  | cons i s ih =>
    simp only [List.flatMap_cons,batch,List.append_assoc,List.map_cons]
    apply List.Perm.append_left
    refine ((ih.append_left _).trans (slide _ _ _)).trans ?_
    apply List.Perm.append_left
    exact (slide [.bonus i] (s.map Tag.localP) (s.map Tag.bonus)).cons _

theorem orderedInput (n : Nat) (E : Edges) : (input n E).Perm (cores n ++ auxs n E) := by
  simpa only [input,cores,auxs,List.append_assoc] using (separate (List.range n)).append_right (E.map Tag.edge)

def boxAt (n i : Nat) (a : Tag) :=
  (i*Small.L n ≤ x n a ∧ x n a ≤ i*Small.L n+30) ∧
  ((n-i)*Small.L n ≤ y n a ∧ y n a ≤ (n-i)*Small.L n+30)

theorem coreBox (n i : Nat) (a : Tag) (h : a ∈ cs i) : boxAt n i a := by
  simp [cs] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [boxAt,x,y,dx,dy]

theorem localBox (n i : Nat) : boxAt n i (.localP i) := by simp [boxAt,x,y]

theorem bonusBox (n i : Nat) : boxAt n i (.bonus i) := by simp [boxAt,x,y]

theorem distant (n i j : Nat) (hi : i<n) (hj : j<n) (h : i ≠ j)
    (E : Edges) (r : Tag → Bool) (a b : Tag) (ha : boxAt n i a) (hb : boxAt n j b) :
    costPair n E r a b = 0 := by
  have hstep (u v : Nat) (hh : u<v) : u*Small.L n+30 < v*Small.L n := by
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

def Proper (n : Nat) (f : Tag → Bool) (r : Nat → Bool) :=
  ∀ i, i < n → ∀ a, f (.core i a) = color (r i) a

private theorem probeCore (n i : Nat) (hi : i<n) (E : Edges) (f : Tag → Bool) (r : Nat → Bool)
    (good : Proper n f r) (t : Tag) (ht : boxAt n i t) (v : Nat)
    (hx : x n t = i*Small.L n+25) (hy : y n t = (n-i)*Small.L n+v) :
    ss (cores n) (costPair n E f t) =
      (mass n E t : Int) * (Small.M n E : Int) * Balanced.probe 25 v (r i) (f t) := by
  have withinSite (a : Corner) : costPair n E f t (.core i a) =
      (mass n E t : Int) * (Small.M n E : Int) * term 25 v (r i) (f t) a := by
    have ex : ((x n t : Int) - x n (.core i a)) = 25-xoff a := by
      rw [hx]; simp [x,(cornerCast a).1]; omega
    have ey : ((y n t : Int) - y n (.core i a)) = (v:Int)-yoff a := by
      rw [hy]; simp [y,(cornerCast a).2.1]; omega
    simp only [costPair,ex,ey,mass,Int.natCast_mul,(cornerCast a).2.2,good i hi,term]
    ac_rfl
  rw [cores,ss_flat]
  let p := (mass n E t : Int)*(Small.M n E : Int)*Balanced.probe 25 v (r i) (f t)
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
        simp only [cs,ss_cons,ss_nil,withinSite,p,Balanced.probe,Int.mul_add,ite_true]
        omega
      · rw [if_neg he]
        have hz (a : Tag) (ha : a ∈ cs j) : costPair n E f t a = 0 :=
          distant _ _ _ hi (List.mem_range.mp hj) (Ne.symm he) _ _ _ _ ht (coreBox _ _ _ ha)
        simpa using ss_ext (cs j) hz
    _ = p := by rw [one _ List.nodup_range,if_pos (List.mem_range.mpr hi)]

theorem localCore (n i : Nat) (hi : i<n) (E : Edges) (f : Tag → Bool) (r : Nat → Bool)
    (good : Proper n f r) : ss (cores n) (costPair n E f (.localP i)) =
    (Small.h n E i : Int) * (Small.M n E : Int) * Balanced.probe 25 0 (r i) (f (.localP i)) :=
  probeCore n i hi E f r good _ (localBox n i) 0 rfl rfl

theorem bonusCore (n i : Nat) (hi : i<n) (E : Edges) (f : Tag → Bool) (r : Nat → Bool)
    (good : Proper n f r) : ss (cores n) (costPair n E f (.bonus i)) =
    (Small.bonus n E i : Int) * (Small.M n E : Int) * Balanced.probe 25 2 (r i) (f (.bonus i)) :=
  probeCore n i hi E f r good _ (bonusBox n i) 2 rfl rfl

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

private def locals (n : Nat) := (List.range n).map Tag.localP ++ (List.range n).map Tag.bonus

private theorem localSite (n : Nat) (t : Tag) (ht : t ∈ locals n) :
    ∃ i, i<n ∧ boxAt n i t ∧ x n t = i*Small.L n+25 := by
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ⟨i,List.mem_range.mp hi,localBox n i,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ⟨i,List.mem_range.mp hi,bonusBox n i,rfl⟩

private theorem localZero (n : Nat) (E : Edges) (f : Tag → Bool) (a b : Tag)
    (ha : a ∈ locals n) (hb : b ∈ locals n) : costPair n E f a b = 0 := by
  obtain ⟨i,hi,ha,hx⟩ := localSite n a ha
  obtain ⟨j,hj,hb,hy⟩ := localSite n b hb
  by_cases h : i=j
  · subst j
    simp [costPair,pairCost,comparable,hx,hy]
  · exact distant n i j hi hj h E f a b ha hb

theorem aux_limits (g : Graph n) (f : Tag → Bool) : 0 ≤ auxEnergy n (pairs g) f ∧
    auxEnergy n (pairs g) f ≤ (Small.U n : Int)*(Small.P n (pairs g))*(pairs g).length := by
  let E := pairs g
  let w := costPair n E f
  let m := fun a => (mass n E a : Int)
  let u := (Small.U n : Int)
  have natSum (s : List Nat) (h : Nat → Nat) : ss s (fun a => (h a : Int)) = ((s.map h).sum : Nat) := by
    induction s <;> simp_all
  have totalMass : ss (auxs n E) m = (Small.P n E : Int) := by
    unfold auxs
    rw [ss_app,ss_app,ss_map,ss_map,ss_map]
    change ss _ (fun i => ((Small.h n E i : Nat) : Int)) +
      ss _ (fun i => ((Small.bonus n E i : Nat) : Int)) + ss E (fun _ => (1:Int)) = _
    simp [natSum,Small.P,Small.H,Small.G]
  have zero (s : List Tag) (hs : ∀ a ∈ s, a ∈ locals n) : pairSum w s = 0 := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      have sub := fun b hb => hs b (List.mem_cons_of_mem _ hb)
      have hz : ss s (w a) = ss s (fun _ => 0) := ss_ext s
        (fun b hb => localZero n E f a b (hs _ (by simp)) (sub _ hb))
      simp [pairSum,hz,ih sub]
  -- Put edges first. Each edge row costs at most U times the entire auxiliary mass.
  have bound (s : Edges) (hs : ∀ a ∈ s, a ∈ E)
      (hm : ss (s.map Tag.edge ++ locals n) m ≤ (Small.P n E : Int)) :
      pairSum w (s.map Tag.edge ++ locals n) ≤ u * (Small.P n E : Int) * s.length := by
    induction s with
    | nil => simp [zero (locals n) (fun _ h => h)]
    | cons a s ih =>
      let ts := s.map Tag.edge ++ locals n
      change m (.edge a) + ss ts m ≤ _ at hm
      have hm' : ss ts m ≤ (Small.P n E : Int) := by
        change (1:Int) + ss ts m ≤ _ at hm
        omega
      have sub := fun b hb => hs b (List.mem_cons_of_mem _ hb)
      have ha : Tag.edge a ∈ auxs n E :=
        List.mem_append_right _ (List.mem_map.mpr ⟨a,hs _ (by simp),rfl⟩)
      have row : ss ts (w (.edge a)) ≤ u * (Small.P n E : Int) := by
        calc
          _ ≤ ss ts (fun b => u*m b) := by
            apply ss_mono; intro b hb
            have hb' : b ∈ auxs n E := by
              rcases List.mem_append.mp hb with h|h
              · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
                exact List.mem_append_right _ (List.mem_map.mpr ⟨v,sub v hv,rfl⟩)
              · exact List.mem_append_left _ h
            have h := boundedPair g f _ _ (auxMember _ _ _ ha) (auxMember _ _ _ hb')
            change w (.edge a) b ≤ (1:Int)*m b*u at h
            simpa only [Int.one_mul,Int.mul_comm] using h
          _ ≤ _ := by rw [ss_mul]; exact Int.mul_le_mul_of_nonneg_left hm' (Int.natCast_nonneg _)
      have ih' := ih sub hm'
      change ss ts (w (.edge a)) + pairSum w ts ≤ _
      rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
      unfold ts at *
      omega
  refine ⟨ps_nonneg _ (costNN _ _ _),?_⟩
  have perm : (auxs n E).Perm (E.map Tag.edge ++ locals n) := List.perm_append_comm
  rw [auxEnergy,ps_perm perm _ (costSym _ _ _)]
  exact bound E (fun _ h => h) (by rw [← ss_perm perm,totalMass]; exact Int.le_refl _)

theorem coreNN (n : Nat) (E : Edges) (f : Tag → Bool) (i : Nat) : 0 ≤ coreBill n E f i := by
  have h := ps_nonneg (cs i) (costNN n E f)
  simp only [cs,pairSum,ss_cons,ss_nil,withinPair] at h
  unfold coreBill internalEnergy
  simp only [Int.mul_add]
  omega

theorem isProper (g : Graph n) (_hn : 0<n) (hs : (pairs g).length ≤ n) (k : Nat) (f : Tag → Bool)
    (ht : price n (pairs g) f ≤ (target n k (pairs g) : Int)) :
    Proper n f (fun i => f (.core i .B)) := by
  let E := pairs g
  let m := (Small.M n E : Int)
  have small : (target n k E : Int) < 2*m^2 := by
    unfold m E
    have h := Int.ofNat_lt.mpr (Small.belowBad g k hs)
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
