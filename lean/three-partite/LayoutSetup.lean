import LayoutPhysical
namespace Gamma.Reduction.Layout
open Transfer Expand

theorem lookup (bs : List Block) (i : Nat) (hi : i < (blocks bs).length) :
    pointAt bs i = (blocks bs)[i] := by
  induction bs generalizing i with
  | nil => simp [blocks] at hi
  | cons v bs ih =>
    change pointAt (v :: bs) i = (List.replicate v.count (point v) ++ blocks bs)[i]
    rw [List.getElem_append]
    simp only [List.length_replicate,List.getElem_replicate,pointAt]
    split
    · rfl
    · apply ih

theorem pt_list (I : Instance) : (allIds I).map (pt I) = blocks I.middles := by
  apply List.ext_getElem
  · simp [allIds]
  · intro i hi hj
    simp only [allIds,List.getElem_map,List.getElem_finRange,pt,Fin.cast]
    exact lookup _ _ hj

theorem total_actual (A b : Nat) (bs : List Block) :
    Reduction.total (transfer A b bs).middles =
    D A bs*Reduction.total bs*A + D A bs*Reduction.total bs := by
  have h := Size.transfer_size A b bs
  change 2*A + Reduction.total (transfer A b bs).middles = _ at h
  unfold Size.shape at h
  exact Nat.add_left_cancel h

theorem base_actual (A b : Nat) (bs : List Block) :
    expandedBase (transfer A b bs) (D A bs*Reduction.total bs*A) = Reduction.base A b bs := by
  let I := transfer A b bs
  have h₁ : Transfer.total (fun i => (pt I i).q + (pt I i).j) (allIds I) =
      (I.middles.map (fun c => (c.q+c.j)*c.count)).sum := by
    have h := tb I.middles (fun p => p.q+p.j)
    rw [← pt_list,tm] at h
    simpa [point,Nat.mul_comm] using h
  have h₂ : Transfer.pairs (sharedID I) (allIds I) = pairConstant I.middles := by
    have h := pb I.middles
    rw [← pt_list,pm] at h
    exact h
  change A^2 + Transfer.total _ (allIds I) + (A^3-A^2) + (D A bs*Reduction.total bs*A)*(2*A^2-A) +
    Transfer.pairs (sharedID I) (allIds I) = _
  rw [h₁,h₂]
  rfl

private theorem ordinary_lookup {A : Nat} (bs : List Block) (i : Nat) (hi : i < Reduction.total bs)
    (ho : ∀ v ∈ bs, ordinary A (point v)) : ordinary A (pointAt bs i) := by
  induction bs generalizing i with
  | nil => simp [Reduction.total] at hi
  | cons b bs ih =>
    simp only [pointAt]
    split
    · exact ho b (by simp)
    · have e : Reduction.total (b :: bs) = b.count + Reduction.total bs := rfl
      exact ih _ (by omega) (fun c hc => ho c (by simp [hc]))

theorem classified_transfer {A b : Nat} {bs : List Block} (h : ∀ v ∈ bs, ordinary A (point v)) :
    classified (transfer A b bs) (D A bs*Reduction.total bs*A) := by
  let d := D A bs
  let K := d*Reduction.total bs*A
  let tail := bs.map (fun p => {p with count := d*p.count})
  have he : Reduction.total (transfer A b bs).middles = K+Reduction.total tail := rfl
  constructor
  · intro i hi
    change pointAt (⟨A,A,K⟩ :: tail) i.val = center A
    change i.val < K at hi
    simp [pointAt,hi,center]
  · intro i hi
    change ordinary A (pointAt (⟨A,A,K⟩ :: tail) i.val)
    change K ≤ i.val at hi
    simp only [pointAt,if_neg (Nat.not_lt_of_ge hi)]
    apply ordinary_lookup
    · have hlt := i.isLt
      omega
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact h u hu

end Gamma.Reduction.Layout
