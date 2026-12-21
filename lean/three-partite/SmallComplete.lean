import SmallDecision
import SmallLayout
import SmallFiber

/-!
# The direct reduction with a single midpoint threshold

All actual counts are T times the normalized counts. Exact energy scaling
changes the units of the point model. A site-dependent lower bound accounts
for triples with one ordinary middle vertex.
-/
namespace Gamma.Reduction.Small
variable {n : Nat}

theorem ordinary_points (g : Graph n) (b : Block) (hb : b ∈ points n (pairs g)) :
    Transfer.ordinary (2*(U n+2)) (point b) := by
  rw [← Geo.actual] at hb
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hw,hh⟩ := Geo.coordinates g t ht
  simp [Geo.blk,point,node,Transfer.ordinary]
  omega

theorem polynomial_bound (g : Graph n) (k : Nat) :
    (reduction g k).size ≤ cSize*(1+n)^5 := size_bound g k

private theorem midpoint {v t err q b r : Nat} (hv : v + q ≤ b + err)
    (hg : t^2*err + r < t^2*q) : t^2*v + r < t^2*b := by
  have h := Nat.mul_le_mul_left (t^2) hv
  rw [Nat.mul_add, Nat.mul_add] at h
  omega

private theorem units (gs : List (Copies.Group Transfer.Point)) (b t : Nat) (ht : 0<t) :
    Copies.attainable (W .L) (W .R) (gs.map (Copies.scale t)) (t^2*b) ↔
    Copies.attainable (W .L) (W .R) gs b :=
  Copies.amplification _ _ gs b t 0 (Nat.pow_pos ht)

/-- A point cost with room for the transfer error gives an accepting schedule.
Every accepting schedule yields a point cost at most the unscaled target. -/
theorem transfer_bounds (g : Graph n) (k : Nat) (hn : 5 ≤ n) (hs : (pairs g).length ≤ n) :
    let bs := points n (pairs g)
    let b := target n k (pairs g)
    ((∃ v, Copies.attainable (W .L) (W .R) (groups bs) v ∧
      T n^2*v + T n*rawErr (2*(U n+2)) bs ≤ T n^2*b) → decisionYes (reduction g k)) ∧
    (decisionYes (reduction g k) → Copies.attainable (W .L) (W .R) (groups bs) b) := by
  dsimp only
  let E := pairs g
  let bs := points n E
  let t := T n
  let A := 2*(U n + 2)
  let b := target n k E
  have ht := positiveT n
  have hpos : 0<t*total bs*16 := Nat.mul_pos (Nat.mul_pos ht (total_pos g (by omega))) (by decide)
  have pad : ∀ v ∈ bs, 2*v.q ≤ A ∧ 2*v.j ≤ A := by
    intro v hv
    change v ∈ points n (pairs g) at hv
    rw [← Geo.actual] at hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hw,hh⟩ := Geo.coordinates g u hu
    simp [A,Geo.blk,node]
    omega
  have hw : t*M n E ≤ t*total bs*16 := by
    have hm : M n E ≤ total bs := by
      unfold bs E
      rw [total_points]
      exact Nat.le_trans (show M n (pairs g) ≤ 6*M n (pairs g) by omega)
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _))
    have := Nat.mul_le_mul_left t hm
    omega
  obtain ⟨up,lo⟩ := arrange A b t bs (ordinary_points g) hpos pad (capacity g hn) (fiber_bound g)
    hw (havePins n A b t E) (cheap g k hs)
  constructor
  · rintro ⟨v,ha,hm⟩
    obtain ⟨u,hu,he⟩ := (units (groups bs) v t ht).mpr ha
    apply up
    · exact ⟨u, hu, Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_right he _) hm)⟩
    · exact Nat.le_trans (Nat.le_add_left _ _) hm
  · exact fun yes => (units (groups bs) b t ht).mp (lo yes)

/-- At the midpoint the point model and the schedule have the same answer. -/
theorem midpoint_test (g : Graph n) (k : Nat) (hn : 5 ≤ n) (hk : k≤n)
    (hs : (pairs g).length ≤ n) (hspan : ∀ i j, (i,j) ∈ pairs g → unit n ≤ j-i) :
    Copies.attainable (W .L) (W .R) (groups (points n (pairs g))) (target n k (pairs g)) ↔
      decisionYes (reduction g k) := by
  obtain ⟨up,lo⟩ := transfer_bounds g k hn hs
  obtain ⟨fwd,rev⟩ := point_bounds g k (by omega) hk hs hspan
  refine ⟨?_, lo⟩
  intro ha
  obtain ⟨v,hv,hm⟩ := fwd (rev ha)
  exact up ⟨v,hv,Nat.le_of_lt (midpoint hm (gap g hs))⟩

/-- Each input and target satisfies both directions of the decision reduction. -/
theorem correct (g : Graph n) (k : Nat) (hn : 5 ≤ n) (hk : k≤n)
    (hs : (pairs g).length ≤ n) (hspan : ∀ i j, (i,j) ∈ pairs g → unit n ≤ j-i) :
    independentYes g k ↔ decisionYes (reduction g k) := by
  rw [← midpoint_test g k hn hk hs hspan]
  obtain ⟨fwd,rev⟩ := point_bounds g k (by omega) hk hs hspan
  refine ⟨?_, rev⟩
  intro yes
  obtain ⟨v,⟨u,hu,he⟩,hv⟩ := fwd yes
  have := epsilon_lt g hs
  exact ⟨u,hu,Nat.le_trans he (by omega)⟩

theorem reduction_family (g : Graph n) (k : Nat) :
    IsGamma (reduction g k).graph ∧ HeightLE3 (reduction g k).graph :=
  ⟨gamma _, height _⟩

/-- The emitted bound equals the full graph baseline plus the midpoint
of the two adjacent independent-set scores, without a slack correction. -/
theorem midpoint_formula (g : Graph n) (k : Nat) (hk : k ≤ n) :
    let E := pairs g
    let I := reduction g k
    let K := T n * total (points n E) * 16
    (I.threshold : Int) = (Layout.expandedBase I K : Int) +
      (T n : Int)^2 * ((base n E : Int) - (M n E : Int) * half n * k
        + (M n E : Int) * quarter n) +
      (T n : Int) * reserve (2*(U n+2)) (points n E) := by
  dsimp only [reduction]
  rw [threshold]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, target_int g k hk]

#print axioms correct
#print axioms polynomial_bound
end Gamma.Reduction.Small
