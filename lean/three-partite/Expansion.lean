import PointScore
import PairBounds

namespace Gamma.Reduction.Expand
open Transfer
abbrev Mark := Point × Side
local notation "T" => Transfer.total
local notation "P" => Transfer.pairs

theorem totalSum (f : α → Nat) (l : List α) : T f l = (l.map f).sum := by
  induction l <;> simp_all [Transfer.total]

theorem ta (l r : List α) (f : α → Nat) : T f (l++r) = T f l + T f r := by
  induction l <;> simp_all [Transfer.total, Nat.add_assoc]

theorem tm (l : List α) (f : β → Nat) (g : α → β) :
    T f (l.map g) = T (fun x => f (g x)) l := by
  induction l <;> simp_all [Transfer.total]

theorem tr (n : Nat) (a : α) (f : α → Nat) : T f (List.replicate n a) = n*f a := by
  induction n <;> simp_all [Transfer.total,List.replicate_succ,Nat.add_mul,Nat.add_comm]

theorem tp (h : l.Perm r) (f : α → Nat) : T f l = T f r := by
  rw [totalSum,totalSum]
  exact List.Perm.sum_nat (h.map f)

theorem pa (l r : List α) (f : α → α → Nat) :
    P f (l++r) = P f l + T (fun u => T (f u) r) l + P f r := by
  induction l <;> simp_all [Transfer.pairs, Transfer.total, ta] <;> omega

theorem pm (l : List α) (f : β → β → Nat) (g : α → β) :
    P f (l.map g) = P (fun u v => f (g u) (g v)) l := by
  induction l <;> simp_all [Transfer.pairs,tm]

theorem pr (n : Nat) (a : α) (f : α → α → Nat) :
    P f (List.replicate n a) = choose2 n * f a a := by
  induction n with
  | zero => simp [Transfer.pairs,choose2]
  | succ n ih => rw [List.replicate_succ,Transfer.pairs,tr,ih,choose2_step,Nat.add_mul]

theorem pp {l r : List α} (h : l.Perm r) (f : α → α → Nat) (sym : ∀ u v, f u v = f v u) :
    P f l = P f r := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [Transfer.pairs, ih, tp h]
  | swap a b t => simp [Transfer.pairs,Transfer.total,sym a b]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

def blocks (bs : List Block) := bs.flatMap (fun b => List.replicate b.count (point b))

@[simp] theorem len_blocks (bs : List Block) : (blocks bs).length = Reduction.total bs := by
  simp [blocks,Reduction.total,List.length_flatMap]

theorem tb (bs : List Block) (f : Point → Nat) :
    T f (blocks bs) = (bs.map (fun b => b.count * f (point b))).sum := by
  induction bs <;> simp_all [blocks,List.flatMap_cons,ta,tr,Transfer.total]

theorem pb (bs : List Block) : P shared (blocks bs) = pairConstant bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change P shared (List.replicate b.count (point b) ++ blocks bs) = _
    rw [pa,pr,tr,tb,ih,pairConstant]
    congr 1
    congr 1
    rw [← totalSum, ← totalSum, ← total_mul]
    apply total_congr
    intro u _
    change b.count*(u.count*common b u) = _
    ac_rfl

def unitMark (p : Point) (l r : Nat) : List Mark :=
  List.replicate l (p,.L) ++ List.replicate r (p,.R)
def spread (gs : List (Copies.Group Point)) :=
  gs.flatMap (fun g => unitMark g.site g.left g.right)
def pe (u v : Mark) := penalty u.1 v.1 u.2 v.2

@[simp] theorem samePoint (p : Point) (a b : Side) : penalty p p a b = 0 := by
  simp [penalty,inversion]

theorem unit_map (p : Point) (l r : Nat) :
    (unitMark p l r).map Prod.fst = List.replicate (l+r) p := by
  induction l with
  | zero => simp [unitMark]
  | succ l ih => simp only [unitMark,List.replicate_succ,List.cons_append,List.map_cons] at ih ⊢; rw [ih, Nat.succ_add, List.replicate_succ]

theorem spread_map (gs : List (Copies.Group Point)) :
    (spread gs).map Prod.fst =
      (Copies.counts gs).flatMap (fun k => List.replicate k.2 k.1) := by
  induction gs with
  | nil => rfl
  | cons a l ih =>
    change (unitMark _ _ _ ++ spread l).map Prod.fst = List.replicate _ _ ++ _
    rw [List.map_append,unit_map,ih]; rfl

private theorem trow (p : Point) (s : Side) (gs : List (Copies.Group Point)) :
    T (pe (p,s)) (spread gs) =
      (match s with
        | .L => Copies.sumPay (W .L p) (fun _ => 0) gs
        | .R => Copies.sumPay (fun _ => 0) (W .R p) gs) := by
  induction gs with
  | nil => cases s <;> rfl
  | cons a gs ih =>
    change T _ (unitMark _ _ _ ++ spread gs) = _
    rw [ta, unitMark, ta, tr, tr, ih]
    cases s <;> simp [Copies.sumPay, Copies.pay, pe, W, penalty] <;> grind

theorem spread_energy (gs : List (Copies.Group Point)) :
    P pe (spread gs) = Copies.energy (W .L) (W .R) gs := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    change P pe (unitMark a.site a.left a.right ++ spread gs) = _
    rw [pa,unitMark,pa,pr,pr,tr,tr,ta,tr,tr,trow,trow,ih]
    simp [pe,Copies.energy,Copies.row]

private theorem regroup {v : Point} {l : List Mark} (h : ∀ a ∈ l, a.1 = v) :
    ∃ a b, a+b=l.length ∧ l.Perm (unitMark v a b) := by
  induction l with
  | nil => exact ⟨0,0,rfl,.nil⟩
  | cons hd tl ih =>
    obtain ⟨a,b,hab,hp⟩ := ih (fun e he => h e (by simp [he]))
    obtain ⟨p,s⟩ := hd
    have ha : p = v := h (p,s) (by simp)
    subst p
    cases s with
    | L =>
      refine ⟨a+1,b,by simp; omega, ?_⟩
      simpa [unitMark,List.replicate_succ] using hp.cons (v,Side.L)
    | R =>
      refine ⟨a,b+1,by simp; omega, ?_⟩
      refine (hp.cons _).trans ?_
      simpa [unitMark,List.replicate_succ] using
        (List.perm_middle (a:=(v,Side.R)) (l₁:=List.replicate a (v,Side.L))
          (l₂:=List.replicate b (v,Side.R))).symm

theorem compress (gs : List (Copies.Group Point)) (l : List Mark)
    (h : l.map Prod.fst = (spread gs).map Prod.fst) :
    ∃ t, Copies.counts t = Copies.counts gs ∧ l.Perm (spread t) := by
  induction gs generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨[],rfl,.nil⟩
    | cons => simp [spread] at h
  | cons a gs ih =>
    let k := a.size
    let pre := l.take k
    let post := l.drop k
    have h' : l.map Prod.fst = List.replicate k a.site ++ (spread gs).map Prod.fst := by
      simpa [spread,unit_map,Copies.Group.size,k] using h
    have hpre : pre.map Prod.fst = List.replicate k a.site := by
      simp [pre, List.map_take, h']
    have hpost : post.map Prod.fst = (spread gs).map Prod.fst := by
      simp [post, List.map_drop, h']
    obtain ⟨t,ht,hp⟩ := ih post hpost
    have hk : pre.length = k := by simpa using congrArg List.length hpre
    obtain ⟨a₁,a₂,hk',hp'⟩ := regroup (l:=pre) (v:=a.site) (by
      intro u hu
      have hm : u.1 ∈ pre.map Prod.fst := List.mem_map_of_mem hu
      rw [hpre] at hm
      exact (List.mem_replicate.mp hm).2)
    refine ⟨⟨a.site,a₁,a₂⟩::t, ?_, ?_⟩
    · simp only [Copies.counts, List.map_cons] at *
      rw [ht]
      simp [Copies.Group.size,hk',hk,k]
    · change l.Perm (unitMark a.site a₁ a₂ ++ spread t)
      simpa [pre,post] using hp'.append hp

end Gamma.Reduction.Expand
