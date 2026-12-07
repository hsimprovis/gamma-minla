import Certificate

namespace Gamma.Example
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def degree (u : Nat) : Nat :=
  if u = 6 then 4 else if u = 2 || (7 ≤ u && u ≤ 9) then 1 else 2

def graph : Graph 15 := fun u v =>
  if u.val = 0 then v.val ≥ 2
  else if u.val = 1 then v.val ≥ 7
  else u.val ≤ 10 && v.val ≥ 11 && v.val < 11 + degree u.val

def best : Order 15 := [0,2,6,1,13,14,7,8,9,10,3,4,5,11,12]
def bestEnd : Order 15 := [0,2,3,4,5,6,1,10,12,7,8,9,11,13,14]

theorem hypotheses : TwoSource graph 0 1 := by
  refine ⟨?_, (height_iff_no_middle_arc _).mpr ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

theorem witness : Feasible graph best ∧ cost graph best = 226 := by
  decide +kernel

theorem endWitness :
    Feasible graph bestEnd ∧ EndChoice graph 0 1 bestEnd ∧ cost graph bestEnd = 227 := by
  have hf : Feasible graph bestEnd := by decide +kernel
  have ha : ∀ y, Eligible graph 0 y → Between bestEnd 0 1 y := by
    decide +kernel
  refine ⟨hf, ⟨fun x hx => (between_eligible hypotheses hf hx).1,
    Or.inl (fun _ y _ hy hn => False.elim (hn (ha y hy)))⟩, ?_⟩
  decide +kernel
end Gamma.Example
