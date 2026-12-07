import ReversePack

namespace Audit2012
open Charge

variable {n t m : Nat} (lo hi : Fin m → Fin n) (p : Node n t m → Nat)
  (h : Valid lo hi p)

include h

private theorem baseline_leaf (i : Fin n) :
    (sumF fun k => 1 + sumF (peerC p i k)) = tri t := by
  have hi : ∀ {k j : Fin t}, p (.leaf i k) = p (.leaf i j) → k = j :=
    fun he => (Node.leaf.inj (h.inj he)).2
  have ht := triangle_pairs (posNodup (finNodup t) (fun k => p (.leaf i k)) hi)
  simp only [Smap,List.length_map,List.length_finRange] at ht
  change 2*(sumF fun k => sumF (peerC p i k)) = t*(t-1) at ht
  rw [Fadd,Fconst]
  unfold tri
  cases t with
  | zero => simp only [Nat.zero_mul,Nat.zero_add] at *; omega
  | succ u =>
    simp only [Nat.succ_sub_one,Nat.mul_succ,Nat.succ_mul] at *
    omega

private theorem bands (e : Fin m) (hne : (lo e).val < (hi e).val) :
    (sumF fun i : Fin n => sumF fun k => leftC lo hi p i k e + rightC lo hi p e i k) =
      t*((hi e).val-(lo e).val+1) := by
  have each (i : Fin n) (k : Fin t) :
      leftC lo hi p i k e + rightC lo hi p e i k = bit (inBand lo hi i e) := by
    have hh : p (.leaf i k) ≠ p (.edge e) := by
      intro he
      have he := h.inj he
      cases he
    simp only [leftC,rightC,bit]
    by_cases hb : inBand lo hi i e <;>
      by_cases he : p (.leaf i k) < p (.edge e) <;>
      by_cases he' : p (.edge e) < p (.leaf i k) <;> simp [hb,he,he'] <;> omega
  have eq : (sumF fun i : Fin n => bit (inBand lo hi i e)) =
      (hi e).val-(lo e).val+1 := by
    have hc := interval_count (n:=n) (lo e).val ((hi e).val+1) (by omega) (hi e).isLt
    have ex (i : Fin n) : bit (inBand lo hi i e) =
        bit ((lo e).val ≤ i.val ∧ i.val < (hi e).val+1) := by
      unfold inBand bit
      split <;> split <;> omega
    rw [Fcongr ex]
    omega
  calc
    _ = sumF (fun i : Fin n => t*bit (inBand lo hi i e)) :=
      Fcongr (fun i => by rw [Fcongr (each i),Fconst])
    _ = _ := by rw [Fmul,eq]

/-- This bound holds for the original feasible arrangement itself. Each
private leaf at a rank in an edge's closed endpoint interval contributes
one interior vertex, either on the edge-source arc or on its private arc.
The terminal ranks require no normal-form assumption on sources. -/
theorem reverse_bound
    (ordered : ∀ i j : Fin n, i.val < j.val → p (.sink i) < p (.sink j))
    (hedge : ∀ e, (lo e).val < (hi e).val) :
    n*tri t + t*m + (t+1)*span lo hi + 2*m ≤ rawCost lo hi p := by
  let D := fun e => (hi e).val - (lo e).val
  let L := fun i k e => leftC lo hi p i k e
  let R := fun e i k => rightC lo hi p e i k
  have hl := Fmono (fun i => Fmono (leaf_pack lo hi p h ordered i))
  have he := Fmono (edge_pack lo hi p h ordered)
  have lh (i : Fin n) : (sumF fun k => 1+sumF (peerC p i k)+sumF (L i k)) =
      tri t + sumF (fun e => sumF (fun k => L i k e)) := by
    rw [Fadd,baseline_leaf lo hi p h,Fswap (L i)]
  rw [Fcongr lh,Fadd,Fconst,Fswap] at hl
  have eh (e : Fin m) : 2 + sumF (anchorC lo hi e) + (sumF fun i => sumF (R e i)) =
      2+D e+(sumF fun i => sumF (R e i)) := by
    have hv := interval_count (n:=n) (lo e).val (hi e).val
      (Nat.le_of_lt (hedge e)) (Nat.le_of_lt (hi e).isLt)
    change 2+sumF (fun i : Fin n => bit ((lo e).val ≤ i.val ∧ i.val < (hi e).val)) + _ = _
    rw [hv]
  rw [Fcongr eh,Fadd,Fadd,Fconst] at he
  have hb (e : Fin m) := bands lo hi p h e (hedge e)
  have hc (e : Fin m) :
      (sumF fun i => sumF fun k => L i k e) + (sumF fun i => sumF (R e i)) =
      t*(D e+1) := by
    rw [← hb]
    rw [← Fadd]
    exact Fcongr (fun i => (Fadd _ _).symm)
  have both := Fcongr hc
  rw [Fadd] at both
  have mac : (sumF fun e => t*(D e+1)) = t*sumF D + t*m := by
    rw [Fmul,Fadd,Fconst,Nat.mul_add,Nat.mul_one]
  rw [mac] at both
  change (n*tri t + _ ≤ _) at hl
  change n*tri t+t*m+(t+1)*sumF D+2*m ≤ _
  unfold rawCost
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms reverse_bound
end Audit2012
