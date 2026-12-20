import MachineSpace
import Quintic
import MachineSize
import MachineWire

/-! Running time is the least fuel for which the transition system halts.
Only the wire input determines the execution. Constants in the upper bound
are independent of the input size, graph and target. -/
namespace Gamma.Reduction.Machine
open Binary

def input (n k : Nat) (a : Array Bool) := (enc (n,k,a.toList)).wire
def output (I : Instance) := (enc (Model.pack (Binary.expected I))).wire

def Model.full (x : Model.Input) : Model.Output :=
  let z := Model.prepare x
  Model.emit (Model.build z.1 z.2.1 z.2.2)

def Program.full : Fast Model.full :=
  Program.emit.comp (Program.build.comp Program.prepare)

theorem full_eq (n k : Nat) (a : Array Bool) :
    Model.full (n,k,a.toList) = Model.pack (expected (Spaced.reduce (cells n a) k)) := by
  unfold Model.full
  rw [Model.prepare_eq]
  exact Model.from_pairs_eq _ _

/-- A single closed program for all input lengths. -/
def program : Code := Program.full.code

def start (bits : List Bool) : WireState := .read program bits []

def elapsed (n k : Nat) (a : Array Bool) :=
  wireCost program (enc (n,k,a.toList))

theorem tree_result (n k : Nat) (a : Array Bool) :
    (program.eval (enc (n,k,a.toList))).1 =
      enc (Model.pack (Binary.expected (Spaced.reduce (cells n a) k))) := by
  exact (Program.full.ok _).trans (congrArg enc (full_eq n k a))

theorem halt_iff (n k : Nat) (a : Array Bool) (fuel : Nat) (bits : List Bool) :
    wireRun fuel (start (input n k a)) = .done bits ↔
    elapsed n k a ≤ fuel ∧ output (Spaced.reduce (cells n a) k) = bits := by
  unfold start input
  rw [wire_steps_eval_iff, tree_result]
  rfl

theorem output_unique (x y : Model.Output) :
    (enc x).wire = (enc y).wire ↔ x = y :=
  ⟨fun h => output_injective (Tree.wire_injective h), congrArg (fun z => (enc z).wire)⟩

theorem input_unique (n k m j : Nat) (a b : Array Bool) :
    input n k a = input m j b ↔ n = m ∧ k = j ∧ a = b := by
  constructor
  · intro h
    have e := input_injective (Tree.wire_injective h)
    change (n,k,a.toList) = (m,j,b.toList) at e
    simpa using e
  · rintro ⟨rfl,rfl,rfl⟩; rfl

private theorem accounting {p : A → B} [Data A] [Data B] (prog : Fast p)
    (s : ∀ y, (enc y).size ≤ 100*(mass (y : B)+1)) :
    ∃ q, Poly q ∧ ∀ x : A, mass x ≤ 4*((enc x).size+1) →
      wireCost prog.code (enc x) ≤ q (enc x).wire.length := by
  obtain ⟨f,hf,h⟩ := prog.bounded
  obtain ⟨c,d,hc⟩ := hf.input
  let r := fun m => c * (4*(m+1)+1)^d
  have hr : Poly r :=
    (Poly.const c).mul ((((Poly.const 4).mul (Poly.id.add (Poly.const 1))).add (Poly.const 1)).pow d)
  refine ⟨_, ((Poly.id.add ((Poly.const 2).mul hr)).add
    ((Poly.const 100).mul (hr.add (Poly.const 1)))).add (Poly.const 3), ?_⟩
  intro x hx
  have hf' : f (mass x) ≤ r (enc x).size := hc _ _ hx
  obtain ⟨ht,hy⟩ := h _ x (Nat.le_refl _)
  have hs := s (p x)
  rw [Tree.wire_length,wireCost,prog.ok]
  omega

/-- The bound is in the actual number of input bits, including headers.
The dense matrix and k ≤ n bound the input norm. -/
theorem polynomial_time :
    ∃ c d : Nat, ∀ (n k : Nat) (a : Array Bool), k ≤ n → a.size = n*n →
      elapsed n k a ≤ c * ((input n k a).length + 1)^d := by
  obtain ⟨q,hq,h⟩ := accounting Program.full output_size
  obtain ⟨c,d,hc⟩ := hq
  exact ⟨c,d, fun n k a hk ha => Nat.le_trans (h _ (input_mass n k a hk ha)) (hc _)⟩

#print axioms halt_iff
#print axioms polynomial_time
end Gamma.Reduction.Machine
