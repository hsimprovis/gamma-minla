import Gamma
import PairBounds

namespace Gamma.Transfer

/-- Count vertices of the arrangement in the half-open range [lo,hi). -/
def window (p : Order n) (lo hi : Nat) : Nat :=
  total (fun v => if lo ≤ pos p v ∧ pos p v < hi then 1 else 0) p

theorem window_size (p : Order n) (lo hi : Nat) (hu : hi ≤ p.length) (hn : p.Nodup) :
    window p lo hi = hi - lo := by
  induction p generalizing lo hi with
  | nil => simp [window, total] at *; omega
  | cons a p ih =>
    have hd := List.nodup_cons.mp hn
    have hh := ih (lo-1) (hi-1) (by simp only [List.length_cons] at hu; omega) hd.2
    have shift : total (fun v => if lo ≤ pos (a::p) v ∧ pos (a::p) v < hi then 1 else 0) p =
        window p (lo-1) (hi-1) := by
      apply total_congr
      intro v hv
      have he : a ≠ v := by intro e; subst v; exact hd.1 hv
      have hpos : pos (a::p) v = pos p v + 1 := by
        simp [pos, List.idxOf_cons, cond_eq_if, he]
      rw [hpos]
      split <;> split <;> omega
    rw [window, total, shift, hh]
    have hpos : pos (a::p) a = 0 := by simp [pos]
    rw [hpos]
    split <;> omega

/-- Count triples (u,c,v) with u→v an arc and c strictly between u and v. -/
def triples (g : Graph n) (p : Order n) : Nat :=
  total (fun e => window p (pos p e.1+1) (pos p e.2)) (arcs g)

theorem cost_eq_arcs_add_triples {g : Graph n} {p : Order n} (hp : Feasible g p) :
    cost g p = (arcs g).length + triples g p := by
  have hn := hp.1.nodup_iff.mpr (nodup_vertices n)
  have mem {e : Fin n × Fin n} (he : e ∈ arcs g) : Arc g e.1 e.2 := by
    unfold arcs at he
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (List.mem_filter.mp hv).2
  have aux (es : List (Fin n × Fin n)) (hs : ∀ e ∈ es, Arc g e.1 e.2) :
      (es.map fun e => pos p e.2 - pos p e.1).sum =
      es.length + total (fun e => window p (pos p e.1+1) (pos p e.2)) es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have ho := hp.2 _ _ (hs e (by simp))
      have hu : pos p e.2 < p.length :=
        List.idxOf_lt_length_of_mem (hp.1.mem_iff.mpr (mem_vertices e.2))
      have hw := window_size p (pos p e.1+1) (pos p e.2) (by omega) hn
      have ht := ih (fun v hv => hs v (by simp [hv]))
      simp only [List.map_cons, List.sum_cons, total, List.length_cons, hw, ht]
      omega
  exact aux (arcs g) (fun _ he => mem he)

#print axioms cost_eq_arcs_add_triples
end Gamma.Transfer
