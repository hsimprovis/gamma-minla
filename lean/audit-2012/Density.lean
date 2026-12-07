import Shared

namespace Audit2012

private theorem cover_length [DecidableEq α] {xs ys : List α}
    (nodup : xs.Nodup) (covered : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    have present := covered a (by simp)
    have len := ih tail (ys := ys.erase a) (by
      intro x hx
      apply (List.mem_erase_of_ne (show x ≠ a by rintro rfl; exact fresh hx)).mpr
      exact covered x (by simp [hx]))
    rw [List.length_erase_of_mem present] at len
    have := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

private theorem distinct_ids (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  have h := congrArg Fin.val eq
  simp only [List.getElem_finRange, Fin.cast] at h
  omega

private theorem row_length (xs : List α) (ys : List β) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Distinct unordered edges occupy two different cells each in an n by n matrix. -/
theorem density_gap {n m : Nat} (lo hi : Fin m → Fin n)
    (ordered : ∀ e, (lo e).val < (hi e).val)
    (uniq : ∀ e d, lo e = lo d → hi e = hi d → e = d) :
    2 * m^2 < n^4 + 1 := by
  let es := List.finRange m
  let vs := List.finRange n
  let forward := es.map (fun e => (lo e, hi e))
  let reverse := es.map (fun e => (hi e, lo e))
  let grid := vs.flatMap (fun x => vs.map (fun y => (x,y)))
  have nd : (forward ++ reverse).Nodup := by
    apply List.nodup_append.mpr
    constructor
    · apply List.pairwise_map.mpr
      apply (distinct_ids m).imp
      intro e d different eq
      exact different (uniq e d (congrArg Prod.fst eq) (congrArg Prod.snd eq))
    constructor
    · apply List.pairwise_map.mpr
      apply (distinct_ids m).imp
      intro e d different eq
      exact different (uniq e d (congrArg Prod.snd eq) (congrArg Prod.fst eq))
    · intro x hx y hy eq
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hy
      have a : lo e = hi d := congrArg Prod.fst eq
      have b : hi e = lo d := congrArg Prod.snd eq
      have h := ordered e
      rw [a,b] at h
      exact (Nat.lt_asymm (ordered d)) h
  have all (i : Fin n) : i ∈ vs := List.mem_ofFn.mpr ⟨i,rfl⟩
  have occupied := cover_length (ys := grid) nd (by
    intro pair _
    exact List.mem_flatMap.mpr ⟨pair.1, all _, List.mem_map.mpr ⟨pair.2,all _,rfl⟩⟩)
  simp only [forward,reverse,grid,vs,es,row_length,List.length_append,
    List.length_map,List.length_finRange] at occupied
  have square := Nat.mul_le_mul occupied (show m ≤ n*n by omega)
  simp only [Nat.add_mul] at square
  simpa [Nat.pow_succ,Nat.mul_assoc,Nat.succ_mul] using Nat.lt_succ_of_le square

/-- The private-star baseline has the exact integer form printed in the paper. -/
theorem printed_base (n : Nat) : n * tri (n^4) = n^5 * (n^4 + 1) / 2 := by
  have parity (t : Nat) : 2 ∣ t*(t+1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod]
    by_cases h : t % 2 = 0
    · simp [h]
    · have h' : (t+1)%2 = 0 := by omega
      simp [h']
  unfold tri
  rw [← Nat.mul_div_assoc n (parity _), ← Nat.mul_assoc]
  simp [Nat.pow_succ, Nat.mul_assoc]

end Audit2012
