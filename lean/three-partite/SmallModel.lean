import PointList
import SmallData
import Balanced

namespace Gamma.Reduction.Small.Geo
open Gamma.Reduction.Geo
open Gadgets Transfer

theorem reflection (n x y u v : Nat) (hy : y ≤ Small.U n) (hv : v ≤ Small.U n)
    (a b : Bool) :
    (penalty (point (Small.node n x y 1)) (point (Small.node n u v 1))
      (if a then .R else .L) (if b then .R else .L) : Int) =
      Gadgets.pairCost ((x:Int) - u) ((y:Int) - v) a b := by
  cases a <;> cases b <;>
    simp [penalty, inversion, point, Small.node, Gadgets.pairCost, Gadgets.comparable,
      Gadgets.magnitude] <;> split <;> split <;> (try split) <;> omega

inductive Tag
  | core (i : Nat) (a : Corner)
  | localP (i : Nat)
  | bonus (i : Nat)
  | edge (p : Nat × Nat)
  deriving DecidableEq

def cs (i : Nat) := [Tag.core i .B,.core i .D,.core i .A,.core i .C]
def batch (i : Nat) := cs i ++ [.localP i, .bonus i]
def input (n : Nat) (E : Edges) := (List.range n).flatMap batch ++ E.map Tag.edge
def auxs (n : Nat) (E : Edges) :=
  (List.range n).map Tag.localP ++ (List.range n).map Tag.bonus ++ E.map Tag.edge
def dx : Corner → Nat | .B => 2 | .D => 4 | .A => 27 | .C => 30
def dy : Corner → Nat | .B => 7 | .D => 11 | .A => 3 | .C => 9
def freq : Corner → Nat | .B | .C => 1 | .D | .A => 2
def x (n : Nat) : Tag → Nat
  | .core i a => i*Small.L n + dx a
  | .localP i => i*Small.L n + 25
  | .bonus i => i*Small.L n + 25
  | .edge (_,j) => j*Small.L n + 16
def y (n : Nat) : Tag → Nat
  | .core i a => (n-i)*Small.L n + dy a
  | .localP i => (n-i)*Small.L n
  | .bonus i => (n-i)*Small.L n + 2
  | .edge (i,_) => (n-i)*Small.L n + 5
def mass (n : Nat) (E : Edges) : Tag → Nat
  | .core _ a => freq a * Small.M n E
  | .localP i => Small.h n E i
  | .bonus i => Small.bonus n E i
  | .edge _ => 1
def blk (n : Nat) (E : Edges) (t : Tag) :=
  Small.node n (x n t) (y n t) (mass n E t)

theorem actual (n : Nat) (E : Edges) : (input n E).map (blk n E) = points n E := by
  unfold input points
  rw [List.map_append, List.map_flatMap, List.map_map]
  have hap {p q r s : List Block} (h : p=q) (k : r=s) : p++r=q++s := by rw [h,k]
  apply hap
  · apply congrArg (fun f => (List.range n).flatMap f); funext i
    simp [batch,cs,Small.core,Small.site,blk,mass,Small.node,x,y,dx,dy,freq]
  · apply List.map_congr_left; rintro ⟨i,j⟩ _
    rfl

theorem nd_map (xs : List α) (f : α → β) (inj : ∀ x y, f x = f y → x = y)
    (hn : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (hn.imp (fun h e => h (inj _ _ e)))

theorem pairs_nd (g : Graph n) : (pairs g).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply nd_map _ _ (by intro a b e; exact Fin.ext (Prod.mk.inj e).2)
    exact (nodup_vertices n).filter _
  · apply (nodup_vertices n).imp; intro a b hab v hv w hw h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨z',_,rfl⟩ := List.mem_map.mp hw
    exact hab (Fin.ext (Prod.mk.inj h).1)

theorem input_nd (g : Graph n) : (input n (pairs g)).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_flatMap.mpr ⟨?_,?_⟩,nd_map _ Tag.edge (by simp) (pairs_nd g),?_⟩
  · intro i _
    simp [batch,cs]
  · apply (List.nodup_range (n:=n)).imp; intro a b hab v hv w hw
    simp only [batch,cs,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false] at hv hw
    rcases hv with h|h|h|h|h|h <;> subst v <;> rcases hw with h|h|h|h|h|h <;> subst w <;> simp_all
  · intro a ha b hb
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp only [batch,cs,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false] at hi
    rcases hi with h|h|h|h|h|h <;> subst a <;> simp

theorem spacing (n : Nat) : 31 ≤ Small.L n := by unfold Small.L; decide

theorem xy_le (n : Nat) (t : Tag) (hy : ∀ i j, t = .edge (i,j) → j < n)
    (hc : ∀ i a, t = .core i a → i<n) (hl : ∀ i, t = .localP i → i<n)
    (hb : ∀ i, t = .bonus i → i<n) :
    x n t ≤ Small.U n ∧ y n t ≤ Small.U n := by
  have ln := spacing n
  have hprod (i : Nat) (hi : i ≤ n) : i*Small.L n ≤ n*Small.L n := Nat.mul_le_mul_right _ hi
  have hu : Small.U n = n*Small.L n + 2*Small.L n := by simp [Small.U,Nat.add_mul]
  cases t with
  | core i a =>
    have := hprod i (by have := hc i a rfl; omega)
    have := hprod (n-i) (by omega)
    cases a <;> simp [x,y,dx,dy,hu] <;> omega
  | localP i =>
    have := hprod i (by have := hl i rfl; omega)
    have := hprod (n-i) (by omega)
    simp [x,y,hu]; omega
  | bonus i =>
    have := hprod i (by have := hb i rfl; omega)
    have := hprod (n-i) (by omega)
    simp [x,y,hu]; omega
  | edge p =>
    obtain ⟨i,j⟩ := p
    have := hprod j (by have := hy i j rfl; omega)
    have := hprod (n-i) (by omega)
    simp [x,y,hu]; omega

theorem in_pairs (g : Graph n) (i j : Nat) (h : (i,j) ∈ pairs g) : i < j ∧ j < n := by
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hv
  have h' := (List.mem_filter.mp ht).2
  simp at h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨h'.1,t.isLt⟩

theorem coordinates (g : Graph n) (t : Tag) (h : t ∈ input n (pairs g)) :
    x n t ≤ Small.U n ∧ y n t ≤ Small.U n := by
  apply xy_le
  all_goals intro i
  · intro j he
    subst t
    simp [input,batch,cs] at h
    exact (in_pairs _ _ _ h).2
  · intro a he
    subst t
    cases a <;> simpa [input,batch,cs] using h
  · rintro rfl
    simpa [input,batch,cs] using h
  · rintro rfl
    simpa [input,batch,cs] using h

def group (p : Block) (r : Bool) : Copies.Group Point :=
  if r then ⟨point p,0,p.count⟩ else ⟨point p,p.count,0⟩
def groupOf (n : Nat) (E : Edges) (r : Tag → Bool) (t : Tag) := group (blk n E t) (r t)
def labeled (n : Nat) (E : Edges) (r : Tag → Bool) := (input n E).map (groupOf n E r)

theorem group_count (p : Block) (r : Bool) : ((group p r).site,(group p r).size) =
    (point p,p.count) := by cases r <;> simp [group,Copies.Group.size]

theorem labeledCounts (n : Nat) (E : Edges) (r : Tag → Bool) :
    Copies.counts (labeled n E r) = Copies.counts (groups (points n E)) := by
  rw [← actual]
  simp [Copies.counts, groups, labeled, List.map_map, Function.comp_def, groupOf,
    Copies.Group.size]
  intro a _
  cases hr : r a <;> simp [group]

private theorem recover (bs : Tag → Block) (xs : List Tag) (hn : xs.Nodup)
    (ys : List (Copies.Group Point)) (hu : Copies.Uniform ys)
    (hc : Copies.counts ys = Copies.counts (groups (xs.map bs))) :
    ∃ r : Tag → Bool, ys = xs.map (fun a => group (bs a) (r a)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => false,rfl⟩
    | cons => simp [Copies.counts,groups] at hc
  | cons t xs ih =>
    cases ys with
    | nil => simp [Copies.counts,groups] at hc
    | cons a ys =>
      obtain ⟨ht,hs⟩ := List.nodup_cons.mp hn
      obtain ⟨ha,hc⟩ := List.cons.inj hc
      obtain ⟨r,hr⟩ := ih hs ys (fun z hz => hu z (by simp [hz])) hc
      have hp : a.site = point (bs t) := (Prod.mk.inj ha).1
      have hv : a.left+a.right = (bs t).count := (Prod.mk.inj ha).2
      let b := decide (a.left = 0)
      have hb : a = group (bs t) b := by
        have h := hu a (by simp)
        cases a with
        | mk p l v =>
          dsimp [b,group] at *
          split <;> simp_all
      refine ⟨fun i => if i=t then b else r i,?_⟩
      simp only [List.map_cons]
      rw [hb,hr]
      congr 1
      apply List.map_congr_left
      intro z hz
      have : z ≠ t := by rintro rfl; contradiction
      simp [this]

def costPair (n : Nat) (E : Edges) (r : Tag → Bool) (a b : Tag) : Int :=
  (mass n E a : Int) * (mass n E b : Int) *
    Gadgets.pairCost ((x n a : Int)-x n b) ((y n a : Int)-y n b) (r a) (r b)

theorem costSym (n : Nat) (E : Edges) (r : Tag → Bool) (a b : Tag) :
    costPair n E r a b = costPair n E r b a := by
  have h (x y u v : Int) (a b : Bool) : pairCost (x-u) (y-v) a b = pairCost (u-x) (v-y) b a := by
    cases a <;> cases b <;> simp [pairCost, comparable,magnitude] <;>
      split <;> split <;> (try split) <;> (try split) <;> omega
  unfold costPair
  rw [h]
  ac_rfl

theorem costNN (n : Nat) (E : Edges) (r : Tag → Bool) (a b : Tag) :
    0 ≤ costPair n E r a b := Int.mul_nonneg
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (pairCost_nonneg ..)

def price (n : Nat) (E : Edges) (r : Tag → Bool) := pairSum (costPair n E r) (input n E)

private def cp (a b : Copies.Group Point) :=
  a.left*b.left*W .L a.site b.site + a.right*b.right*W .R a.site b.site

private theorem row_cons (a b : Copies.Group Point) (s : List (Copies.Group Point)) :
    Copies.row (W .L) (W .R) a (b::s) = cp a b + Copies.row (W .L) (W .R) a s := by
  simp only [Copies.row,cp,Copies.sumPay,List.map_cons,List.sum_cons,Copies.pay]
  grind

private theorem cp_eq (g : Graph n) (r : Tag → Bool) (a b : Tag)
    (ha : a ∈ input n (pairs g)) (hb : b ∈ input n (pairs g)) :
    (cp (groupOf n (pairs g) r a) (groupOf n (pairs g) r b) : Int) =
      costPair n (pairs g) r a b := by
  have re := reflection n (x n a) (y n a) (x n b) (y n b) (coordinates g _ ha).2
    (coordinates g _ hb).2 (r a) (r b)
  cases hr : r a <;> cases ht : r b <;>
    simp [cp, costPair, groupOf, group, hr, ht, blk, W, point,Small.node] at re ⊢ <;>
    first | rw [re] | simp [pairCost]

theorem labeledEnergy (g : Graph n) (r : Tag → Bool) :
    (Copies.energy (W .L) (W .R) (labeled n (pairs g) r) : Int) = price n (pairs g) r := by
  let us := input n (pairs g)
  let m := groupOf n (pairs g) r
  let f := costPair n (pairs g) r
  have row (a : Tag) (ha : a ∈ us) (s : List Tag) (hs : ∀ z ∈ s, z ∈ us) :
      (Copies.row (W .L) (W .R) (m a) (s.map m) : Int) = ss s (f a) := by
    induction s with
    | nil => simp [Copies.row,Copies.sumPay]
    | cons b s ih =>
      rw [List.map_cons,row_cons,Int.natCast_add,ss_cons,
        cp_eq g r a b ha (hs b (by simp)),ih (fun z hz => hs z (by simp [hz]))]
  have all (s : List Tag) (hs : ∀ z ∈ s, z ∈ us) :
      (Copies.energy (W .L) (W .R) (s.map m) : Int) = pairSum f s := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      rw [List.map_cons,Copies.energy,Int.natCast_add,pairSum,
        row b (hs _ (by simp)) s (fun z hz => hs z (by simp [hz])),
        ih (fun z hz => hs z (by simp [hz]))]
  exact all us (fun _ h => h)

theorem attainable_iff (g : Graph n) (b : Nat) :
    Copies.attainable (W .L) (W .R) (groups (points n (pairs g))) b ↔
    ∃ r, price n (pairs g) r ≤ (b : Int) := by
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨u,hu,unif,hle⟩ := Copies.roundLabels (W .L) (W .R) t
    rw [← actual] at ht
    obtain ⟨r,hr⟩ := recover _ _ (input_nd g) u unif (hu.trans ht)
    refine ⟨r,?_⟩
    rw [← labeledEnergy]
    change u = labeled n (pairs g) r at hr
    rw [← hr]
    omega
  · rintro ⟨r,hr⟩
    refine ⟨labeled _ _ r,labeledCounts _ _ _,?_⟩
    rw [← labeledEnergy] at hr
    omega

end Gamma.Reduction.Small.Geo
