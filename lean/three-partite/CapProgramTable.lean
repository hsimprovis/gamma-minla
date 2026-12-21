import CapProgramBound

/-!
The table program emits four header values, four entries per mobile
and two per guard. The guard positions are implicit in row order.
One instruction is charged per scalar write and per row iteration.
-/
namespace Cap.Machine
open Gamma.Reduction.Binary

def noVars : Empty → Int := Empty.elim
def slot (k : Nat) : Unit → Int := fun _ => k

structure Table where
  mobiles : Expr Empty
  guards : Expr Empty
  weighted : Expr Empty
  unweighted : Expr Empty
  lo : Expr Unit
  hi : Expr Unit
  w : Expr Unit
  p : Expr Unit
  guardW : Expr Unit
  guardP : Expr Unit

namespace Table
variable {V : Type}

def header (t : Table) := [t.mobiles, t.guards, t.weighted, t.unweighted]
def mobileRow (t : Table) := [t.lo, t.hi, t.w, t.p]
def guardRow (t : Table) := [t.guardW, t.guardP]

def writes (xs : List (Expr V)) (I : Input) (s : V → Int) :=
  (xs.map fun x => Expr.steps I x s + 1).sum

def rows (count : Expr Empty) (xs : List (Expr Unit)) (I : Input) :=
  ((List.finRange (Expr.eval I count noVars).toNat).map fun i =>
    writes xs I (slot i.val) + 1).sum

/-- Header values are retained for use as loop bounds. -/
def steps (t : Table) (I : Input) :=
  writes t.header I noVars + rows t.mobiles t.mobileRow I + rows t.guards t.guardRow I

def rowsSafe (count : Expr Empty) (xs : List (Expr Unit)) (I : Input) (M : Nat) :=
  ∀ i, i < (Expr.eval I count noVars).toNat → ∀ x ∈ xs, Expr.Safe I M x (slot i)

def Safe (t : Table) (I : Input) (M : Nat) :=
  (∀ x ∈ t.header, Expr.Safe I M x noVars) ∧
  rowsSafe t.mobiles t.mobileRow I M ∧ rowsSafe t.guards t.guardRow I M

private theorem writesBound (xs : List (Expr V)) :
    ∃ p, Poly p ∧ ∀ n (I : Input) (s : V → Int), I.Fits n → (∀ v, (s v).natAbs ≤ n) →
      writes xs I s ≤ p n ∧ ∀ M, p n ≤ M → ∀ x ∈ xs, Expr.Safe I M x s := by
  induction xs with
  | nil => exact ⟨_,Poly.const 0,fun _ _ _ _ _ => by simp [writes]⟩
  | cons x xs ih =>
    obtain ⟨p,hp,a⟩ := x.safe_bound
    obtain ⟨q,hq,b⟩ := ih
    refine ⟨_,(hp.add (Poly.const 1)).add hq, ?_⟩
    intro n I s hi hs
    obtain ⟨hw,hr⟩ := b n I s hi hs
    refine ⟨?_,?_⟩
    · have := (a n I s hi hs _ (Nat.le_refl _)).root.1
      simp only [writes,List.map_cons,List.sum_cons] at hw ⊢
      omega
    · intro M hm y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact a n I s hi hs M (by omega)
      · exact hr M (by omega) y h

private theorem rowsBound (count : Expr Empty) (xs : List (Expr Unit)) :
    ∃ p, Poly p ∧ ∀ n (I : Input), I.Fits n →
      rows count xs I ≤ p n ∧ ∀ M, p n ≤ M → rowsSafe count xs I M := by
  obtain ⟨p,hp,a⟩ := count.bounded
  obtain ⟨q,hq,b⟩ := writesBound xs
  let r := fun n => q (n+p n)
  have hr : Poly r := poly_comp hq (Poly.id.add hp)
  refine ⟨_,(hp.mul (hr.add (Poly.const 1))).add hr,?_⟩
  intro n I hi
  let k := (Expr.eval I count noVars).toNat
  have hk : k ≤ p n := by
    have := (a n I noVars hi (fun v => nomatch v)).2
    unfold k; omega
  have ok (i : Nat) (h : i < k) := b (n+p n) I (slot i) (hi.mono (by omega))
    (fun v => by simp only [slot,Int.natAbs_natCast]; omega)
  constructor
  · have aux (l : List (Fin k)) :
        (l.map (fun i => writes xs I (slot i.val)+1)).sum ≤ l.length * (r n+1) := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add ih (Nat.add_le_add_right (ok i.val i.isLt).1 1)
    have h := aux (List.finRange k)
    rw [List.length_finRange] at h
    exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_right _ hk) (Nat.le_add_right _ _))
  · intro M hm i h
    exact (ok i h).2 M (show r n ≤ M by omega)

theorem bounded (t : Table) :
    ∃ p, Poly p ∧ ∀ n (I : Input), I.Fits n → t.steps I ≤ p n ∧ t.Safe I (p n) := by
  obtain ⟨p,hp,a⟩ := writesBound t.header
  obtain ⟨q,hq,b⟩ := rowsBound t.mobiles t.mobileRow
  obtain ⟨r,hr,c⟩ := rowsBound t.guards t.guardRow
  refine ⟨_,(hp.add hq).add hr,?_⟩
  intro n I hi
  obtain ⟨h₁,s₁⟩ := a n I noVars hi (fun v => nomatch v)
  obtain ⟨h₂,s₂⟩ := b n I hi
  obtain ⟨h₃,s₃⟩ := c n I hi
  exact ⟨Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃, s₁ _ (by omega), s₂ _ (by omega), s₃ _ (by omega)⟩

end Table
end Cap.Machine
