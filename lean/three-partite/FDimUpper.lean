import DimBase

/-!
# Three orders and a fractional realizer for prefix graphs

All orders break ties by the actual vertex index or its negative. In particular
the construction works even when the labels of several vertices coincide.
-/
namespace Gamma.Dim
open Reduction Classical

namespace UpperProof

variable {n : Nat}

/-- Lexicographic order on (region, slot, tie breaker). -/
private structure Key where
  region : Int
  slot : Int
  tie : Int

private def before (x y : Key) : Prop :=
  x.region < y.region ∨ (x.region = y.region ∧
    (x.slot < y.slot ∨ (x.slot = y.slot ∧ x.tie < y.tie)))

private theorem before_irrefl (x : Key) : ¬ before x x := by
  simp [before]

private theorem before_trans {x y z : Key} (h : before x y) (k : before y z) :
    before x z := by
  unfold before at *
  omega

private theorem before_total {x y : Key} (ht : x.tie ≠ y.tie) :
    before x y ∨ before y x := by
  unfold before
  omega

private inductive Mode where
  | left | right | inside | mix

/-- Even slots are endpoint labels. Odd slots are the gaps immediately
after a source, or immediately before a sink in descending order. -/
private def key (m : Mode) (b : Bool) (i : Nat) : Vertex → Key
  | .source a =>
    match m with
    | .left | .mix => ⟨0, 2 * (a : Int), i⟩
    | .right | .inside => ⟨0, -2 * (a : Int), -(i : Int)⟩
  | .middle q j =>
    match m with
    | .left => ⟨0, 2 * (q : Int) + 1, i⟩
    | .right => ⟨2, -2 * (j : Int) - 1, i⟩
    | .inside => ⟨1, -2 * (q : Int) - 1, -(i : Int)⟩
    | .mix => if b then ⟨0, 2 * (q : Int) + 1, i⟩ else ⟨2, -2 * (j : Int) - 1, i⟩
  | .sink a =>
    match m with
    | .left | .inside => ⟨2, 2 * (a : Int), i⟩
    | .right | .mix => ⟨2, -2 * (a : Int), -(i : Int)⟩

private theorem tie_abs (m : Mode) (b : Bool) (i : Nat) (x : Vertex) :
    (key m b i x).tie = i ∨ (key m b i x).tie = -(i : Int) := by
  cases x <;> cases m <;> cases b <;> simp [key]

private theorem key_arc (m : Mode) (b c : Bool) (i j : Nat) {x y : Vertex}
    (h : joins x y = true) :
    before (key m b i x) (key m c j y) := by
  cases x <;> cases y <;> simp [joins] at h
  all_goals cases m <;> simp [before, key] <;> (try split) <;> (try simp_all) <;> omega

private abbrev Coins (n : Nat) := Fin n → Bool

private def ext (v : Fin n → Vertex) (m : Mode) (c : Coins n) :
    Ext (fromVertices v) where
  lt i j := before (key m (c i) i.val (v i)) (key m (c j) j.val (v j))
  irrefl _ := before_irrefl _
  trans h k := before_trans h k
  total {i j} h := by
    apply before_total
    have hi := tie_abs m (c i) i.val (v i)
    have hj := tie_abs m (c j) j.val (v j)
    omega
  arc h := key_arc m _ _ _ _ h

private noncomputable def score (i j : Nat) (x y : Vertex)
    (m : Mode) (b c : Bool) : Nat :=
  if before (key m b i x) (key m c j y) then 1 else 0

/-- The fixed orders cover each direction. With the interior order counted
twice and one mixed order per Boolean pair, the coverage is at least three. -/
private theorem local_cover (i j : Nat) (x y : Vertex) (hne : i ≠ j)
    (hxy : ¬ joins x y = true) (hyx : ¬ joins y x = true) :
    let s := score i j x y
    let d := s .left false false + (s .right false false + s .inside false false)
    1 ≤ d ∧ 3 ≤ d + s .inside false false +
      (s .mix false false + s .mix true false + s .mix false true + s .mix true true) := by
  cases x <;> cases y <;> simp [joins, score, before, key] at *
  all_goals repeat' first | omega | split

private def standard (v : Fin n → Vertex) : List (Ext (fromVertices v)) :=
  [ext v .left (fun _ => false), ext v .right (fun _ => false),
   ext v .inside (fun _ => false)]

private theorem three (v : Fin n → Vertex) : Three (fromVertices v) := by
  refine ⟨standard v, rfl, ?_⟩
  intro i j h
  obtain ⟨hne, hxy, hyx⟩ := h
  simp only [standard, hits_cons, hits_nil, Nat.add_zero]
  exact (local_cover i.val j.val (v i) (v j) (by omega) hxy hyx).1

/-- A block gives masses 1/8, 1/8 and 1/4 to the three fixed orders
and the remaining half to the mixed order selected by the given coins. -/
private def block (v : Fin n → Vertex) (c : Coins n) : List (Ext (fromVertices v)) :=
  let m := ext v .mix c
  standard v ++ [ext v .inside (fun _ => false), m, m, m, m]

private def flip (k : Fin n) (c : Coins n) : Coins n :=
  fun i => if i = k then !(c i) else c i

private theorem flip_flip (k : Fin n) (c : Coins n) : flip k (flip k c) = c := by
  funext i
  simp [flip]
  split <;> simp_all

private theorem flip_comm (k r : Fin n) (c : Coins n) :
    flip k (flip r c) = flip r (flip k c) := by
  funext i
  simp only [flip]
  split <;> split <;> rfl

/-- Branch on keeping or flipping the coin at each index. -/
private def family (v : Fin n → Vertex) : List (Fin n) → Coins n → List (Ext (fromVertices v))
  | [], c => block v c
  | k :: l, c => family v l c ++ family v l (flip k c)

private theorem family_length (v : Fin n → Vertex) (l : List (Fin n)) (c : Coins n) :
    (family v l c).length = 8 * 2 ^ l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons k l ih => simp [family, ih, Nat.pow_succ]; omega

private theorem hits_flip (v : Fin n → Vertex) (l : List (Fin n)) (c : Coins n)
    (i j k : Fin n) (hk : k ∈ l) :
    hits (family v l (flip k c)) i j = hits (family v l c) i j := by
  induction l generalizing c with
  | nil => simp at hk
  | cons r l ih =>
    simp only [family, hits_append]
    rcases List.mem_cons.mp hk with e | h
    · subst r
      rw [flip_flip, Nat.add_comm]
    · rw [flip_comm r k, ih _ h, ih _ h]

private theorem block_hits (v : Fin n → Vertex) (c : Coins n) (i j : Fin n) :
    let s := score i.val j.val (v i) (v j)
    hits (block v c) i j =
      s .left false false + (s .right false false + s .inside false false) +
      s .inside false false + 4 * s .mix (c i) (c j) := by
  simp only [block, standard, hits_append, hits_cons, hits_nil, Nat.add_zero]
  unfold score
  simp only [ext]
  omega

private theorem block_cover (v : Fin n → Vertex) (c : Coins n) (i j : Fin n)
    (h : Inc (fromVertices v) i j) :
    12 ≤ hits (block v c) i j + hits (block v (flip i c)) i j +
      hits (block v (flip j c)) i j + hits (block v (flip i (flip j c))) i j := by
  obtain ⟨hne, hxy, hyx⟩ := h
  have hc := (local_cover i.val j.val (v i) (v j) (by omega) hxy hyx).2
  simp only [block_hits, flip, ite_true, if_neg hne, if_neg (Ne.symm hne)]
  cases c i <;> cases c j <;> simp only [Bool.not_true, Bool.not_false] <;> omega

/-- Sum over four choices at the queried indices, keeping all other coins
fixed. During induction the list need not yet contain either index. -/
private theorem family_cover (v : Fin n → Vertex) (l : List (Fin n)) (c : Coins n)
    (i j : Fin n) (h : Inc (fromVertices v) i j) :
    12 * 2 ^ l.length ≤
      hits (family v l c) i j +
      hits (family v l (flip i c)) i j +
      hits (family v l (flip j c)) i j +
      hits (family v l (flip i (flip j c))) i j := by
  induction l generalizing c with
  | nil => exact block_cover v c i j h
  | cons k l ih =>
    simp only [List.length_cons, Nat.pow_succ, family, hits_append]
    rw [flip_comm k i c, flip_comm k j c, flip_comm k i (flip j c), flip_comm k j c]
    have h₁ := ih c
    have h₂ := ih (flip k c)
    omega

private theorem fractional (v : Fin n → Vertex) : Upper (fromVertices v) := by
  let l := List.finRange n
  let c : Coins n := fun _ => false
  refine ⟨family v l c, 3 * 2 ^ l.length, Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), ?_, ?_⟩
  · intro i j h
    have hh := family_cover v l c i j h
    rw [hits_flip v l c i j i (mem_vertices i), hits_flip v l c i j j (mem_vertices j),
        hits_flip v l (flip j c) i j i (mem_vertices i),
        hits_flip v l c i j j (mem_vertices j)] at hh
    omega
  · rw [family_length]
    omega

end UpperProof

/-- On every graph formed from prefix labels, the fractional dimension is
at most 8/3 and the ordinary dimension is at most three. -/
theorem upper {n : Nat} (v : Fin n → Vertex) :
    Upper (fromVertices v) ∧ Three (fromVertices v) :=
  ⟨UpperProof.fractional v, UpperProof.three v⟩

end Gamma.Dim
