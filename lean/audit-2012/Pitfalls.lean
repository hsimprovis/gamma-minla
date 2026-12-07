import Shared

namespace Audit2012.Pitfalls

/-- The circular left shift on the closed interval from a to b. -/
def shift (a b x : Nat) := if x=a then b else if a<x ∧ x≤b then x-1 else x

private theorem shift_inj {a b x y : Nat} (ab : a ≤ b)
    (h : shift a b x = shift a b y) : x = y := by
  unfold shift at h
  split at h <;> split at h <;> repeat' split at h
  all_goals omega

private theorem shift_bound {a b x N : Nat} (hb : b < N) (hx : x < N) : shift a b x < N := by
  unfold shift
  split <;> (try split) <;> omega

namespace First

def noEdge : Fin 0 → Fin 2 := Fin.elim0

/-- U₁, u₂₁, v₁, remaining leaves of v₂, v₂ (paper's one-based subscripts). -/
def before : Node 2 16 0 → Nat
  | .edge e => Fin.elim0 e
  | .sink i => if i.val=0 then 17 else 33
  | .leaf i k => if i.val=0 then k.val else if k.val=0 then 16 else 17+k.val

def after (v : Node 2 16 0) := shift 16 17 (before v)

theorem before_valid : Valid noEdge noEdge before where
  inj := by
    intro u v h
    cases u <;> cases v <;> try exact Fin.elim0 (by assumption : Fin 0)
    all_goals simp only [before] at h
    all_goals repeat' split at h
    all_goals (try simp only [Node.sink.injEq,Node.leaf.injEq,Fin.ext_iff]) <;> omega
  leaf_lt := by decide
  edge_lo := by decide
  edge_hi := by decide

theorem after_valid : Valid noEdge noEdge after where
  inj := fun h => before_valid.inj (shift_inj (by decide : 16 ≤ 17) h)
  leaf_lt := by decide
  edge_lo := by decide
  edge_hi := by decide

theorem before_bounded (v) : before v < 34 := by
  cases v with
  | edge e => exact e.elim0
  | sink i => simp only [before]; split <;> omega
  | leaf i k => simp only [before]; split <;> (try split) <;> omega

theorem after_bounded (v) : after v < 34 := shift_bound (by decide) (before_bounded v)

/-- Only the single offending private leaf is in the printed closed interval. -/
def q := (List.finRange 16).countP fun k =>
  16 ≤ before (.leaf 1 k) ∧ before (.leaf 1 k) ≤ 17

def movedLength (p : Node 2 16 0 → Nat) := p (.sink 1) - p (.leaf 1 0)

theorem first_shift_facts :
    before (.leaf 1 0) + 1 = before (.sink 0) ∧ before (.sink 0) < before (.sink 1) ∧
    q = 1 ∧ (∀ k : Fin 16, k.val ≠ 0 → before (.sink 0) < before (.leaf 1 k)) ∧
    movedLength before - movedLength after = 1 ∧
    ¬ (q + 1 ≤ movedLength before - movedLength after) ∧
    rawCost noEdge noEdge before = 289 ∧ rawCost noEdge noEdge after = 272 ∧
    (16+1)*1+2*tri 16 = 289 := by decide

end First

namespace Second

def low : Fin 1 → Fin 3 := fun _ => 1
def high : Fin 1 → Fin 3 := fun _ => 2

/-- The shared source precedes three consecutive private-star blocks. -/
def before : Node 3 81 1 → Nat
  | .edge _ => 0
  | .sink i => 82 + 82*i.val
  | .leaf i k => 1 + 82*i.val + k.val

def after (v : Node 3 81 1) := shift 0 163 (before v)

theorem before_valid : Valid low high before where
  inj := by
    intro u v h
    cases u <;> cases v
    case edge.edge e d => exact congrArg Node.edge (Subsingleton.elim e d)
    all_goals simp only [before] at h
    all_goals (try simp only [Node.sink.injEq,Node.leaf.injEq,Fin.ext_iff]) <;> omega
  leaf_lt := by decide
  edge_lo := by decide
  edge_hi := by decide

theorem after_valid : Valid low high after where
  inj := fun h => before_valid.inj (shift_inj (by decide : 0 ≤ 163) h)
  leaf_lt := by decide
  edge_lo := by decide
  edge_hi := by decide

theorem before_bounded (v) : before v < 247 := by
  cases v <;> simp [before] <;> omega

theorem after_bounded (v) : after v < 247 := shift_bound (by decide) (before_bounded v)

def q := (List.finRange 81).countP fun k => before (.edge 0) < before (.leaf 1 k)

/-- Property (*) holds for every earlier/later terminal pair in the starting order. -/
theorem first_property (i j : Fin 3) (k : Fin 81)
    (h : before (.sink i) < before (.sink j)) : before (.sink i) < before (.leaf j k) := by
  simp only [before] at h ⊢
  omega

set_option maxRecDepth 4096 in
theorem second_shift_facts :
    before (.edge 0) = 0 ∧ before (.sink 1)-1 = 163 ∧ q = 81 ∧
    rawCost low high before = 10373 ∧ rawCost low high after = 10128 ∧
    rawCost low high before - rawCost low high after = 245 ∧
    rawCost low high before - rawCost low high after ≠ q ∧
    (81+1)*4+3*tri 81+81*1+2*1^2 = 10374 := by decide

end Second
end Audit2012.Pitfalls
