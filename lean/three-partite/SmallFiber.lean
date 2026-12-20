import SmallSize

/-! A fixed coordinate can meet core copies from at most one site. -/
namespace Gamma.Reduction.Small
open Layout Expand

variable {n : Nat}

private def axis (d : Bool) (p : Transfer.Point) := if d then p.q else p.j
private def hits (d : Bool) (k : Nat) (b : Block) :=
  b.count * (if axis d (point b) = k then 1 else 0)

private theorem hits_le (d : Bool) (k : Nat) (b : Block) : hits d k b ≤ b.count := by
  unfold hits
  split <;> simp

private theorem site_hits (d : Bool) (k i : Nat) (hi : i < n) (E : Edges) :
    ((core n E i).map (hits d k)).sum ≤ h n E i + bonus n E i +
      (if (if d then k/32 else k/32-1) = i then 6*M n E else 0) := by
  let add := fun x y => node n (i*L n+x) ((n-i)*L n+y)
  let m := M n E
  have one (x y c : Nat) (hx : x < 31) (hy : 2 ≤ y) (hz : y ≤ 31) :
      hits d k (add x y c) ≤ if (if d then k/32 else k/32-1) = i then c else 0 := by
    by_cases ha : (if d then k/32 else k/32-1) = i
    · rw [if_pos ha]
      exact hits_le d k (add x y c)
    · rw [if_neg ha]
      unfold hits
      split
      · rename_i hb
        cases d <;> simp [axis, point, add, node,U,L] at ha hb <;> omega
      · simp
  have h₁ := one 2 7 m (by decide) (by decide) (by decide)
  have h₂ := one 4 11 (2*m) (by decide) (by decide) (by decide)
  have h₃ := one 27 3 (2*m) (by decide) (by decide) (by decide)
  have h₄ := one 30 9 m (by decide) (by decide) (by decide)
  have h₅ := hits_le d k (add 25 0 (h n E i))
  have h₆ := hits_le d k (add 25 2 (bonus n E i))
  simp only [core,site,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [add,m] at h₁ h₂ h₃ h₄ h₅ h₆
  change _ ≤ h n E i at h₅
  change _ ≤ bonus n E i at h₆
  by_cases hi' : (if d then k/32 else k/32-1) = i <;>
    simp only [if_pos,if_neg,hi',not_false_eq_true] at * <;> omega

private theorem sites_hits (d : Bool) (k : Nat) (E : Edges) (xs : List Nat)
    (hx : xs.Nodup) (hn : ∀ i ∈ xs, i < n) :
    ((xs.flatMap (core n E)).map (hits d k)).sum ≤
    (xs.map (h n E)).sum + (xs.map (bonus n E)).sum +
    (if (if d then k/32 else k/32-1) ∈ xs then 6*M n E else 0) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hx
    specialize ih hb (fun j hj => hn j (by simp [hj]))
    have h₁ := site_hits d k i (hn i (by simp)) E
    simp only [List.flatMap_cons,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons,
      List.mem_cons]
    by_cases he : (if d then k/32 else k/32-1) = i
    · rw [if_pos he] at h₁
      rw [he,if_neg ha] at ih
      rw [if_pos (Or.inl he)]
      omega
    · rw [if_neg he] at h₁
      simp only [he,false_or]
      omega

private theorem probe_hits (d : Bool) (k n : Nat) (E : Edges) :
    ((E.map (probe n)).map (hits d k)).sum ≤ E.length := by
  induction E with
  | nil => simp
  | cons e E ih =>
    have he := hits_le d k (probe n e)
    cases e
    change _ ≤ 1 at he
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem fiber_bound (g : Graph n) (d : Bool) (k : Nat) :
    ((points n (pairs g)).map (fun b =>
      b.count * (if (if d then (point b).q else (point b).j) = k then 1 else 0))).sum ≤
      7*M n (pairs g) := by
  change ((points n (pairs g)).map (hits d k)).sum ≤ _
  rw [points,List.map_append,List.sum_append_nat]
  have h₁ := sites_hits (n:=n) d k (pairs g) _ List.nodup_range (fun _ h => List.mem_range.mp h)
  have h₂ := probe_hits d k n (pairs g)
  have h₃ := P_mass g
  unfold P H G at h₃
  have hk : (if (if d then k/32 else k/32-1) ∈ List.range n then 6*M n (pairs g) else 0) ≤ 6*M n (pairs g) := by split <;> (try split) <;> omega
  omega

theorem capacity (g : Graph n) (hn : 0 < n) :
    2*(T n*(7*M n (pairs g)))*(2*(U n+2)) ≤ T n*total (points n (pairs g))*512 := by
  have ha : 2*(U n+2) ≤ 196*n := by unfold U L; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
  rw [total_points]
  apply Nat.le_trans _ (Nat.mul_le_mul_right 512 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  calc
    _ = (2*7*196)*(n*T n*M n (pairs g)) := by ac_rfl
    _ ≤ (6*512)*(n*T n*M n (pairs g)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ac_rfl

end Gamma.Reduction.Small
