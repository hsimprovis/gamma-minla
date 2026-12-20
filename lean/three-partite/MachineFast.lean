import MachineCore
import BitPolynomial

/-! Proof-carrying programs. The norm of a number is its value, not the
size of its binary encoding. This deliberately stronger input measure for
intermediate bounds is related to the actual input tree in the final proof. -/
namespace Gamma.Reduction.Machine
open Binary

class Data (A : Type) where
  enc : A → Tree
  mass : A → Nat

export Data (enc mass)

instance : Data Nat := ⟨Tree.num, fun n => n⟩
instance : Data Bool := ⟨Tree.bit, fun _ => 1⟩
instance [Data A] [Data B] : Data (A × B) :=
  ⟨fun x => .node (enc x.1) (enc x.2), fun x => mass x.1 + mass x.2⟩

def encList [Data A] : List A → Tree
  | [] => .nil
  | x :: xs => .node (enc x) (encList xs)
def weight [Data A] : List A → Nat
  | [] => 0
  | x :: xs => mass x + weight xs + 1
instance [Data A] : Data (List A) := ⟨encList, weight⟩

variable {A B C D : Type} [Data A] [Data B] [Data C] [Data D]
@[simp] theorem mass_pair (x : A) (y : B) : mass (x,y) = mass x + mass y := rfl
@[simp] theorem mass_nat (x : Nat) : mass x = x := rfl
@[simp] theorem mass_bool (x : Bool) : mass x = 1 := rfl
@[simp] theorem mass_nil : mass ([] : List A) = 0 := rfl
@[simp] theorem mass_cons (x : A) (xs : List A) : mass (x::xs) = mass x + mass xs + 1 := rfl
@[simp] theorem enc_pair (x : A) (y : B) : enc (x,y) = .node (enc x) (enc y) := rfl
@[simp] theorem enc_cons (x : A) (xs : List A) : enc (x::xs) = .node (enc x) (enc xs) := rfl
@[simp] theorem enc_nil : enc ([] : List A) = .nil := rfl
theorem len_le (xs : List A) : xs.length ≤ mass xs := by
  induction xs <;> simp_all <;> omega
theorem head_le {x : A} {xs : List A} (h : x ∈ xs) : mass x ≤ mass xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp h with rfl|hh
    · omega
    · have := ih hh; omega

structure Fast (f : A → B) where
  code : Code
  ok : ∀ x, (code.eval (enc x)).1 = enc (f x)
  bounded : ∃ p : Nat → Nat, Poly p ∧ ∀ (n : Nat) (x : A), mass x ≤ n →
    (code.eval (enc x)).2 ≤ p n ∧ mass (f x) ≤ p n

namespace Fast

def ident : Fast (fun x : A => x) where
  code := .id
  ok _ := rfl
  bounded := ⟨_, Poly.id.add (Poly.const 1), fun n x h => ⟨Nat.succ_pos n, by omega⟩⟩

def fst : Fast (fun x : A × B => x.1) where
  code := .left
  ok _ := rfl
  bounded := ⟨_, Poly.id.add (Poly.const 1), fun n x h =>
    ⟨Nat.succ_pos n, by change mass x.1 + mass x.2 ≤ n at h; omega⟩⟩

def snd : Fast (fun x : A × B => x.2) where
  code := .right
  ok _ := rfl
  bounded := ⟨_, Poly.id.add (Poly.const 1), fun n x h =>
    ⟨Nat.succ_pos n, by change mass x.1 + mass x.2 ≤ n at h; omega⟩⟩

def literal : Tree → Code
  | .nil => .nil
  | .node a b => .pair (literal a) (literal b)

theorem literal_ok (t x : Tree) : (literal t).eval x = (t,t.size) := by
  induction t <;> simp_all [literal, Code.eval, Tree.size]

def const (b : B) : Fast (fun _ : A => b) where
  code := literal (enc b)
  ok x := by rw [literal_ok]
  bounded := by
    refine ⟨_, Poly.const ((enc b).size + mass b), fun n x _ => ?_⟩
    rw [literal_ok]
    exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

def comp {f : B → C} {g : A → B} (p : Fast f) (q : Fast g) :
    Fast (fun x => f (g x)) where
  code := .comp p.code q.code
  ok x := by simp only [Code.eval, q.ok, p.ok]
  bounded := by
    obtain ⟨u,hu,bu⟩ := p.bounded
    obtain ⟨v,hv,bv⟩ := q.bounded
    obtain ⟨c,d,hc⟩ := hu.input
    refine ⟨_, (hv.add ((Poly.const c).mul ((hv.add (Poly.const 1)).pow d))).add (Poly.const 1),
      fun n x h => ?_⟩
    obtain ⟨t,r⟩ := bv n x h
    obtain ⟨a,b⟩ := bu _ _ r
    have := hc (v n) (v n) (Nat.le_refl _)
    simp only [Code.eval,q.ok]
    omega

def pair {f : A → B} {g : A → C} (p : Fast f) (q : Fast g) :
    Fast (fun x => (f x,g x)) where
  code := .pair p.code q.code
  ok x := by simp only [Code.eval,p.ok,q.ok,enc_pair]
  bounded := by
    obtain ⟨u,hu,bu⟩ := p.bounded
    obtain ⟨v,hv,bv⟩ := q.bounded
    refine ⟨_, (hu.add hv).add (Poly.const 1),fun n x h => ?_⟩
    obtain ⟨t,r⟩ := bv n x h
    obtain ⟨a,b⟩ := bu n x h
    simp only [Code.eval,mass_pair]
    omega

def cond {f : A → Bool} {g h : A → B} (p : Fast f) (q : Fast g) (r : Fast h) :
    Fast (fun x => if f x then g x else h x) where
  code := .branch p.code q.code r.code
  ok x := by
    cases e : f x <;> simp only [Code.eval,p.ok,e] <;> first | exact r.ok x | exact q.ok x
  bounded := by
    obtain ⟨u,hu,bu⟩ := p.bounded
    obtain ⟨v,hv,bv⟩ := q.bounded
    obtain ⟨w,hw,bw⟩ := r.bounded
    refine ⟨_, ((hu.add hv).add hw).add (Poly.const 1),fun n x h' => ?_⟩
    obtain ⟨t,_⟩ := bu n x h'
    obtain ⟨a,b⟩ := bv n x h'
    obtain ⟨c,d⟩ := bw n x h'
    cases e : f x <;> simp [Code.eval,p.ok,e,show enc true = Tree.node .nil .nil from rfl,
      show enc false = Tree.nil from rfl] <;> omega

def congr {f g : A → B} (p : Fast f) (e : ∀ x, f x = g x) : Fast g :=
  (funext e : f = g) ▸ p

end Fast
end Gamma.Reduction.Machine
