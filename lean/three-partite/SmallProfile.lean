import SmallData
import SchedulingResults

/-! The first site gives a seven-cycle obstruction at the reduced scale. -/
namespace Gamma.Reduction.Small
variable {n : Nat}

private theorem first_site (E : Edges) (b : Nat) (hn : 0 < n) :
    let I := transfer (U n + 2) b (T n) (points n E)
    Dim.Lower I.graph ∧ Dim.Path3 I.graph := by
  intro I
  have hL : 10 ≤ L n := by
    have : 0 < (3+n)^3 := Nat.pow_pos (by omega)
    unfold L
    omega
  have hU : U n = n * L n + 2 * L n := Nat.add_mul _ _ _
  have ht : 0 < T n := Nat.pow_pos (show 0 < L n by omega)
  have hm : 0 < M n E := Nat.pow_pos (show 0 < L n by omega)
  have hh : 0 < h n E 0 := by unfold h; omega
  have get (i j count : Nat) (hp : node n i (n * L n + j) count ∈ core n E 0)
      (hc : 0 < count) :
      ∃ u, I.vertex u = .middle (i + 1) (U n + 1 - (n * L n + j)) := by
    have mem : node n i (n * L n + j) count ∈ points n E :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hn, hp⟩)
    exact Dim.expandedMiddle I rfl ht mem hc
  obtain ⟨u,hu⟩ := get 5 0 _ (by simp [core, site]) hh
  obtain ⟨v,hv⟩ := get 6 2 (2 * M n E) (by simp [core, site]) (by omega)
  obtain ⟨w,hw⟩ := get 8 8 _ (by simp [core, site]) hm
  have ha : I.A = U n + 2 := rfl
  apply Dim.triple hu hv hw <;> omega

/-- The same interval, dimension and endpoint restrictions hold in either direction. -/
theorem restricted (g : Graph n) (k : Nat) (hn : 0 < n)
    (ho : ∀ p ∈ points n (pairs g), Transfer.ordinary (U n + 2) (point p)) :
    Schedule.Restricted (reduction g k).graph ∧
    Schedule.Restricted (Dim.dual (reduction g k).graph) := by
  let I := reduction g k
  obtain ⟨lo, path⟩ := first_site (pairs g) (target n k (pairs g)) hn
  obtain ⟨hi, three⟩ := Dim.upper I.vertex
  have hp : Dim.Profile I.graph :=
    ⟨height I.vertex, path, lo, hi, Dim.exact_three lo three⟩
  have he : Dim.CompleteEnds I.graph :=
    Dim.good_ends (Nat.zero_lt_succ _)
      (Layout.good_of_classified (classified_transfer (t := T n) (b := target n k (pairs g)) ho))
  obtain ⟨a, d⟩ := Dim.interval I
  exact ⟨⟨a, hp, he⟩, ⟨d, hp.reverse, fun s t hs ht => he t s ht hs⟩⟩

end Gamma.Reduction.Small
