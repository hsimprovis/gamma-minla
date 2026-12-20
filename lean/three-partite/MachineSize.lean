import MachineDigits
import MachineModel
import MachineFast

/-! Encodings of the source matrix and of the six output fields.
The source matrix has a cell for every ordered pair, so its encoded length
also bounds the two numerical input parameters on valid instances. -/
namespace Gamma.Reduction.Machine

variable {A B : Type} [Data A] [Data B]

private theorem bit_inj : Function.Injective (fun b : Bool => enc b) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

private theorem pair_inj (ha : Function.Injective (fun a : A => enc a))
    (hb : Function.Injective (fun b : B => enc b)) :
    Function.Injective (fun p : A × B => enc p) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨e,f⟩ := Tree.node.inj h
  exact Prod.ext (ha e) (hb f)

private theorem list_inj (ha : Function.Injective (fun a : A => enc a)) :
    Function.Injective (fun xs : List A => enc xs) := by
  intro xs
  induction xs with
  | nil => rintro (_ | ⟨y,ys⟩) h <;> first | rfl | contradiction
  | cons x xs ih =>
    rintro (_ | ⟨y,ys⟩) h
    · contradiction
    obtain ⟨e,f⟩ := Tree.node.inj h
    rw [ha e, ih f]

theorem input_injective : Function.Injective (fun x : Model.Input => enc x) :=
  pair_inj num_injective (pair_inj num_injective (list_inj bit_inj))

theorem output_injective : Function.Injective (fun o : Model.Output => enc o) :=
  let rows := list_inj (list_inj bit_inj)
  pair_inj num_injective (pair_inj rows (pair_inj rows (pair_inj (list_inj num_injective)
    (pair_inj num_injective num_injective))))

-- Each cons node adds one unit of mass, enough to pay for the node
-- and the constant part of the element's size bound, even in nested lists.
private theorem list_size (h : ∀ a : A, (enc a).size ≤ 6*mass a + 5) (xs : List A) :
    (enc xs).size ≤ 6*mass xs + 5 := by
  induction xs with
  | nil => simp [Tree.size]
  | cons x xs ih =>
    rw [enc_cons, Tree.size, mass_cons]
    have := h x
    omega

private theorem nat_size (n : Nat) : (enc n).size ≤ 6*mass n + 5 := by
  change (Tree.num n).size ≤ 6*n+5
  have := num_size n
  omega

private theorem bit_size (b : Bool) : (enc b).size ≤ 6*mass b + 5 := by
  cases b <;> decide

theorem output_size (o : Model.Output) : (enc o).size ≤ 100*(mass o + 1) := by
  rcases o with ⟨n,rs,cs,ds,c,b⟩
  have hn := nat_size n
  have hr := list_size (list_size bit_size) rs
  have hc := list_size (list_size bit_size) cs
  have hd := list_size nat_size ds
  have ha := nat_size c
  have hb := nat_size b
  simp only [Tree.size, mass_pair]
  omega

private theorem bits_mass (xs : List Bool) : mass xs = 2*xs.length := by
  induction xs <;> simp_all <;> omega

private theorem list_length (xs : List A) : xs.length ≤ (enc xs).size := by
  induction xs <;> simp only [List.length_nil, List.length_cons, enc_nil, enc_cons, Tree.size] <;>
    omega

theorem input_mass (n k : Nat) (a : Array Bool) (hk : k ≤ n) (ha : a.size = n*n) :
    mass (n,k,a.toList) ≤ 4*((enc (n,k,a.toList)).size + 1) := by
  have hn : n ≤ n*n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.mul_succ]; omega
  have hl := list_length a.toList
  simp only [mass_pair, mass_nat, bits_mass, Array.length_toList, ha, Tree.size] at hl ⊢
  omega

end Gamma.Reduction.Machine
