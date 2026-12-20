import LinearCoins
import ScheduleBounds

/-!
# A linear-size fractional realizer

We label every vertex, including the endpoints, by its index plus one.
Only middle vertices consult their coins. This avoids a separate enumeration
of the middles and uses at most 16n extensions when n is positive.
-/
namespace Gamma.Dim
open Reduction UpperProof
variable {n : Nat}

/-- A finite certificate of the 8/3 upper bound with linear total length. -/
def LinearUpper (g : Graph n) : Prop :=
  ∃ (xs : List (Ext g)) (k : Nat),
    0 < k ∧ Fold xs k ∧ 3 * xs.length ≤ 8 * k ∧ xs.length ≤ 16 * (n + 1)

namespace LinearCoins

private def blocks (v : Fin n → Vertex) (rs : List Row) :=
  rs.flatMap fun r => block v (fun i => r i.val)

private theorem blocks_length (v : Fin n → Vertex) (rs : List Row) :
    (blocks v rs).length = 8 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hb (c : Coins n) : (block v c).length = 8 := rfl
    unfold blocks at *
    rw [List.flatMap_cons, List.length_append, hb, ih, List.length_cons]
    omega

private theorem blocks_hits (v : Fin n → Vertex) (rs : List Row) (i j : Fin n) :
    let s := score i.val j.val (v i) (v j)
    let a := s .left false false + (s .right false false + s .inside false false) +
      s .inside false false
    hits (blocks v rs) i j =
      rs.length * a + 4 * (rs.map fun r => s .mix (r i.val) (r j.val)).sum := by
  induction rs with
  | nil => simp [blocks]
  | cons r rs ih =>
    unfold blocks at *
    simp only [List.flatMap_cons, hits_append, block_hits, ih, List.length_cons,
      List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

end LinearCoins

/-- Enumerate one block of eight extensions per seed. -/
def linearFamily (v : Fin n → Vertex) (d : Nat) : List (Ext (fromVertices v)) :=
  LinearCoins.blocks v (LinearCoins.rows d)

theorem linearFamily_length (v : Fin n → Vertex) (d : Nat) :
    (linearFamily v d).length = 8 * 2^d := by
  rw [linearFamily, LinearCoins.blocks_length, LinearCoins.length]

theorem linearFamily_fold (v : Fin n → Vertex) (d : Nat) (hn : n < 2^d) :
    Fold (linearFamily v d) (3 * 2^d) := by
  intro i j h
  obtain ⟨hne, hxy, hyx⟩ := h
  have hne' : i.val ≠ j.val := by omega
  have hc := (local_cover i.val j.val (v i) (v j) hne' hxy hyx).2
  rw [linearFamily, LinearCoins.blocks_hits, LinearCoins.length]
  rw [← LinearCoins.total, LinearCoins.pair d i.val j.val (by omega) (by omega) hne',
    ← Nat.mul_add, Nat.mul_comm 3]
  exact Nat.mul_le_mul_left _ hc

theorem LinearUpper.reverse {g : Graph n} (h : LinearUpper g) : LinearUpper (dual g) := by
  obtain ⟨xs,k,hk,hf,hr,hl⟩ := h
  exact ⟨_, k, hk, fold_opposite hf, by simpa using hr, by simpa using hl⟩

/-- Both certificates have the same size and multiplicity under reversal. -/
theorem linearUpper (v : Fin n → Vertex) :
    LinearUpper (fromVertices v) ∧ LinearUpper (dual (fromVertices v)) := by
  suffices h : LinearUpper (fromVertices v) from ⟨h, h.reverse⟩
  let d := n.log2 + 1
  refine ⟨linearFamily v d, 3 * 2^d, Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
    linearFamily_fold v d Nat.lt_log2_self, ?_, ?_⟩
  · rw [linearFamily_length]
    omega
  · rw [linearFamily_length, Nat.pow_succ]
    by_cases hn : n = 0
    · subst n
      decide
    · have := Nat.log2_self_le hn
      omega

end Gamma.Dim
