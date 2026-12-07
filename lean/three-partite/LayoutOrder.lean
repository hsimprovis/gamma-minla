import Layout

namespace Gamma.Reduction.Layout

def orderBy (key : Fin n → Nat) : Order n :=
  (List.finRange n).mergeSort (fun a b => key a ≤ key b)

theorem orderBy_perm (key : Fin n → Nat) : (orderBy key).Perm (List.finRange n) :=
  List.mergeSort_perm _ _

private theorem forward (key : Fin n → Nat) {u v : Fin n} (h : key u < key v)
    (p : Order n) (hs : p.Pairwise (fun x y => key x ≤ key y)) (hu : u ∈ p) :
    pos p u < pos p v := by
  have huv : u ≠ v := by intro he; subst v; omega
  induction p with
  | nil => simp at hu
  | cons x q ih =>
    obtain ⟨hx, hq⟩ := List.pairwise_cons.mp hs
    by_cases he : x = u
    · subst x
      simp [pos, List.idxOf_cons, cond_eq_if, huv]
    · have huq := (List.mem_cons.mp hu).resolve_left (Ne.symm he)
      have hv : x ≠ v := by
        intro hv
        subst x
        have := hx u huq
        omega
      simpa [pos, List.idxOf_cons, cond_eq_if, he, hv] using ih hq huq

theorem key_forward (key : Fin n → Nat) {u v : Fin n} (h : key u < key v) :
    pos (orderBy key) u < pos (orderBy key) v := by
  have hs : (orderBy key).Pairwise (fun x y => key x ≤ key y) := by
    have hs := List.sorted_mergeSort (le:=fun x y => decide (key x ≤ key y))
      (fun _ _ _ hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc))) (fun a b => by simp; omega) (List.finRange n)
    simpa only [decide_eq_true_eq] using hs
  exact forward key h _ hs ((orderBy_perm key).mem_iff.mpr (mem_vertices u))

theorem key_lt_iff (key : Fin n → Nat) (inj : ∀ {u v}, key u = key v → u = v)
    (u v : Fin n) : pos (orderBy key) u < pos (orderBy key) v ↔ key u < key v := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy (key u) (key v) with hlt | he | hgt
    · exact hlt
    · have he := inj he
      subst v
      omega
    · have := key_forward key hgt
      omega
  · exact key_forward key

end Gamma.Reduction.Layout
