import CapProgramPad
import CapInstance
import CapFront

/-! Uniformity of the emitted tables. A single program handles every
size and every target for the fixed cap parameter R. -/
namespace Cap.Machine
open Layout Gamma.Reduction.Binary
variable {n e R : Nat}

namespace Table
/-- Mobile endpoints are gap indices. The physical endpoints in the
interval order are twice these values. A guard t has both endpoints
equal to 2t+1, so its position needs no additional data column. -/
structure Emits (t : Table) (I : Input) (P : Source n e R) (k : Nat) : Prop where
  mobiles : t.mobiles.eval I noVars = P.m
  guards : t.guards.eval I noVars = P.guards
  weighted : t.weighted.eval I noVars = P.weighted k
  unweighted : t.unweighted.eval I noVars = P.unweighted k
  lo : ∀ i, t.lo.eval I (slot i.val) = P.order.a i
  hi : ∀ i, t.hi.eval I (slot i.val) = P.order.b i
  w : ∀ i, t.w.eval I (slot i.val) = P.weight (.inl i)
  p : ∀ i, t.p.eval I (slot i.val) = P.duration (.inl i)
  guardW : ∀ i, t.guardW.eval I (slot i.val) = P.weight (.inr i)
  guardP : ∀ i, t.guardP.eval I (slot i.val) = P.duration (.inr i)

theorem pad_emits {t : Table} {I : Input} {P : Source n e R} {k : Nat}
    (h : t.Emits I.padded P k) : t.pad.Emits I P k := by
  cases h
  constructor <;> simp only [pad, Expr.eval_pad] <;> assumption

end Table

namespace Assembly

/-- The index type contains the whole family of instances at fixed R. -/
structure Query (R : Nat) where
  n : Nat
  e : Nat
  src : Source n e R
  k : Nat

def base (R : Nat) : Env (Query R) Empty where
  input x := Input.ofSource x.src x.k
  vars _ := noVars

theorem front (R : Nat) : (base R).Front (n:=Query.n) (e:=Query.e) Query.src :=
  Env.Front.ofSource (k:=Query.k) fun _ => rfl

theorem key (R : Nat) : (base R).GN Query.k := .k _

abbrev RowQuery (r : Query R → Nat) := Sigma (fun x => Fin (r x))

def row (r : Query R → Nat) : Env (RowQuery r) Unit where
  input x := (base R).input x.1
  vars x := slot x.2.val

theorem row_front (r : Query R → Nat) : (row r).Front
    (n:=fun x => x.1.n) (e:=fun x => x.1.e) (R:=R) (fun x => x.1.src) :=
  Env.Front.ofSource (k:=fun x => x.1.k) fun _ => rfl

theorem index (r : Query R → Nat) : (row r).GN (fun x => x.2.val) :=
  ⟨.var (), fun _ => rfl⟩

def m (x : Query R) := x.src.m
def g (x : Query R) := x.src.guards

structure Components (R : Nat) : Prop where
  mobiles : (base R).GN m
  guards : (base R).GN g
  weighted : (base R).Good (fun x => x.src.weighted x.k)
  unweighted : (base R).Good (fun x => x.src.unweighted x.k)
  lo : (row (R:=R) m).GN (fun x => x.1.src.order.a x.2)
  hi : (row (R:=R) m).GN (fun x => x.1.src.order.b x.2)
  w : (row (R:=R) m).Good (fun x => x.1.src.weight (.inl x.2))
  p : (row (R:=R) m).Good (fun x => x.1.src.duration (.inl x.2))
  guardW : (row (R:=R) g).Good (fun x => x.1.src.weight (.inr x.2))
  guardP : (row (R:=R) g).Good (fun x => x.1.src.duration (.inr x.2))

theorem Components.table (h : Components R) :
    ∃ t : Table, ∀ {n e} (P : Source n e R) (k : Nat), t.Emits (Input.ofSource P k) P k := by
  obtain ⟨mobiles,hm⟩ := h.mobiles
  obtain ⟨guards,hg⟩ := h.guards
  obtain ⟨weighted,hwt⟩ := h.weighted
  obtain ⟨unweighted,hut⟩ := h.unweighted
  obtain ⟨lo,hl⟩ := h.lo
  obtain ⟨hi,hh⟩ := h.hi
  obtain ⟨w,hw⟩ := h.w
  obtain ⟨p,hp⟩ := h.p
  obtain ⟨guardW,ha⟩ := h.guardW
  obtain ⟨guardP,hb⟩ := h.guardP
  refine ⟨⟨mobiles,guards,weighted,unweighted,lo,hi,w,p,guardW,guardP⟩,?_⟩
  intro n e P k
  let x : Query R := ⟨n,e,P,k⟩
  exact ⟨hm x,hg x,hwt x,hut x,fun i => hl ⟨x,i⟩,fun i => hh ⟨x,i⟩,
    fun i => hw ⟨x,i⟩,fun i => hp ⟨x,i⟩,fun i => ha ⟨x,i⟩,fun i => hb ⟨x,i⟩⟩

theorem Components.assemble (h : Components R) (hR : 3 ≤ R) :
    ∃ (t : Table) (p : Nat → Nat), Poly p ∧ ∀ {n e : Nat} (P : TwoPage n e) (k : Nat), k ≤ n →
      t.Emits (Input.ofTwoPage P k) (P.attach hR) (k+1) ∧
      t.steps (Input.ofTwoPage P k) ≤ p (n+e) ∧ t.Safe (Input.ofTwoPage P k) (p (n+e)) := by
  obtain ⟨t,ht⟩ := h.table
  obtain ⟨p,hp,b⟩ := t.pad.bounded
  refine ⟨t.pad,p,hp,?_⟩
  intro n e P k hk
  refine ⟨Table.pad_emits ?_,b _ _ (Input.fits_twoPage P k hk)⟩
  rw [Input.padded_eq P hR k]
  exact ht _ _

end Assembly
end Cap.Machine
