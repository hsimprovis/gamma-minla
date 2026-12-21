import SmallSize

/-! A coordinate meets either a single heavy block or only auxiliary blocks. -/
namespace Gamma.Reduction.Small
open Layout Expand

variable {n : Nat}

private def axis (d : Bool) (p : Transfer.Point) := if d then p.q else p.j
private def hits (d : Bool) (k : Nat) (b : Block) :=
  b.count * (if axis d (point b) = k then 1 else 0)

private theorem hits_eq (d : Bool) (k : Nat) (b : Block) :
    hits d k b = if axis d (point b) = k then b.count else 0 := by
  unfold hits
  split <;> simp

-- Residues of the two local auxiliary blocks and the edge probes.
private abbrev auxiliary (d : Bool) (k : Nat) :=
  (d = true ∧ (k % 32 = 26 ∨ k % 32 = 17)) ∨
  (d = false ∧ (k % 32 = 1 ∨ k % 32 = 31 ∨ k % 32 = 28))

private def owner (d : Bool) (k : Nat) := if d then k/32 else k/32-1

private theorem site_hits (d : Bool) (k i : Nat) (hi : i < n) (E : Edges) :
    ((core n E i).map (hits d k)).sum ≤
      if auxiliary d k then h n E i + bonus n E i
      else if owner d k = i then 2*M n E else 0 := by
  cases d <;>
    simp [core,site,hits_eq,axis,point,node,U,L,auxiliary,owner]
  all_goals repeat' first | omega | split

private theorem sites_hits (d : Bool) (k : Nat) (E : Edges) (xs : List Nat)
    (hx : xs.Nodup) (hn : ∀ i ∈ xs, i < n) :
    ((xs.flatMap (core n E)).map (hits d k)).sum ≤
      if auxiliary d k then (xs.map (h n E)).sum + (xs.map (bonus n E)).sum
      else if owner d k ∈ xs then 2*M n E else 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hx
    specialize ih hb (fun j hj => hn j (by simp [hj]))
    have h₁ := site_hits d k i (hn i (by simp)) E
    simp only [List.flatMap_cons,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons,
      List.mem_cons]
    by_cases haux : auxiliary d k
    · rw [if_pos haux] at h₁ ih ⊢
      omega
    rw [if_neg haux] at h₁ ih ⊢
    by_cases he : owner d k = i
    · rw [if_pos he] at h₁
      rw [he,if_neg ha] at ih
      rw [if_pos (Or.inl he)]
      omega
    · rw [if_neg he] at h₁
      simp only [he,false_or]
      omega

private theorem probe_hits (d : Bool) (k n : Nat) (E : Edges) :
    ((E.map (probe n)).map (hits d k)).sum ≤ if auxiliary d k then E.length else 0 := by
  induction E with
  | nil => simp
  | cons e E ih =>
    have he : hits d k (probe n e) ≤ if auxiliary d k then 1 else 0 := by
      cases e
      cases d <;> simp [hits_eq,axis,point,probe,node,U,L,auxiliary] <;> split <;> split <;> omega
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    by_cases ha : auxiliary d k <;> simp only [ha,if_true,if_false] at * <;> omega

theorem fiber_bound (g : Graph n) (d : Bool) (k : Nat) :
    ((points n (pairs g)).map (fun b =>
      b.count * (if (if d then (point b).q else (point b).j) = k then 1 else 0))).sum ≤
      2*M n (pairs g) := by
  change ((points n (pairs g)).map (hits d k)).sum ≤ _
  rw [points,List.map_append,List.sum_append_nat]
  have h₁ := sites_hits (n:=n) d k (pairs g) _ List.nodup_range (fun _ h => List.mem_range.mp h)
  have h₂ := probe_hits d k n (pairs g)
  have h₃ := P_mass g
  unfold P H G at h₃
  by_cases haux : auxiliary d k
  · rw [if_pos haux] at h₁ h₂
    omega
  · rw [if_neg haux] at h₁ h₂
    split at h₁ <;> omega

theorem capacity (g : Graph n) (hn : 5 ≤ n) :
    (T n*(2*M n (pairs g)))*((2*(U n+2))/2) ≤ T n*total (points n (pairs g))*16 := by
  have ha : (2*(U n+2))/2 ≤ 48*n := by unfold U L; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
  rw [total_points]
  apply Nat.le_trans _ (Nat.mul_le_mul_right 16 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  rw [show 48 = 3*16 by decide, show 6 = 2*3 by decide]
  exact Nat.le_of_eq (by ac_rfl)

end Gamma.Reduction.Small
