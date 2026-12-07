import Shared

namespace Audit2012

/-- A permutation of the input vertices, written in both directions. -/
structure Order (n : Nat) where
  rank : Fin n → Fin n
  vertex : Fin n → Fin n
  vr : ∀ i, vertex (rank i) = i
  rv : ∀ i, rank (vertex i) = i

def Order.inverse (o : Order n) : Order n := ⟨o.vertex, o.rank, o.rv, o.vr⟩

theorem Order.rank_inj (o : Order n) {i j} (h : o.rank i = o.rank j) : i=j := by
  simpa [o.vr] using congrArg o.vertex h

private theorem fin_mem (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val, by simp, by simp⟩

private theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp [Fin.ext_iff]; omega

theorem Order.sum_rank (o : Order n) (f : Fin n → Nat) :
    sumF (fun i => f (o.rank i)) = sumF f := by
  have hr : ((List.finRange n).map o.rank).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    simp only [List.getElem_map] at he
    have eq := o.rank_inj he
    simp [Fin.ext_iff, Nat.ne_of_lt hij] at eq
  have hp : ((List.finRange n).map o.rank).Perm (List.finRange n) := by
    apply List.perm_iff_count.mpr
    intro i
    have hm : i ∈ (List.finRange n).map o.rank :=
      List.mem_map.mpr ⟨o.vertex i, fin_mem _, o.rv i⟩
    simp [hr.count, (fin_nodup n).count, hm, fin_mem]
  simpa [sumF, Function.comp_def] using (hp.map f).sum_nat

/-- Sort arbitrary distinct terminal positions; ranks are their indices in that list. -/
theorem order_from_positions (x : Fin n → Nat) (inj : ∀ i j, x i = x j → i = j) :
    ∃ o : Order n, ∀ i j, i.val < j.val → x (o.vertex i) < x (o.vertex j) := by
  let l := (List.finRange n).mergeSort (fun a b => x a ≤ x b)
  have hp : l.Perm (List.finRange n) := List.mergeSort_perm _ _
  have len : l.length = n := hp.length_eq.trans List.length_finRange
  let v : Fin n → Fin n := fun i => l[i.val]'(by simpa only [len] using i.isLt)
  have ascending : l.Pairwise (fun a b => x a ≤ x b) := by
    have h := List.sorted_mergeSort (le := fun a b => decide (x a ≤ x b))
      (fun _ _ _ h g => decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true g)))
      (fun a b => by simp; omega) (List.finRange n)
    simpa [l] using h
  have nd : l.Nodup := hp.nodup_iff.mpr (fin_nodup n)
  have strict : ∀ i j : Fin n, i.val < j.val → x (v i) < x (v j) := by
    intro i j h
    have hle := List.pairwise_iff_getElem.mp ascending i.val j.val (by simpa only [len] using i.isLt) (by simpa only [len] using j.isLt) h
    have hne := List.pairwise_iff_getElem.mp nd i.val j.val (by simpa only [len] using i.isLt) (by simpa only [len] using j.isLt) h
    exact Nat.lt_of_le_of_ne hle (fun eq => hne (inj _ _ eq))
  have vinj (i j : Fin n) (he : v i = v j) : i = j := by
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((Nat.ne_of_lt (strict i j h)) (congrArg x he))
    · exact Fin.ext h
    · exact False.elim ((Nat.ne_of_lt (strict j i h)) (congrArg x he.symm))
  have onto (u : Fin n) : ∃ i, v i = u := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (hp.mem_iff.mpr (fin_mem u))
    exact ⟨⟨i,len ▸ hi⟩,eq⟩
  let r := fun u => Classical.choose (onto u)
  have hvr : ∀ u, v (r u) = u := fun u => Classical.choose_spec (onto u)
  exact ⟨⟨r,v,hvr, fun i => vinj _ _ (hvr (v i))⟩, strict⟩

end Audit2012
