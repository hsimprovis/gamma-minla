import CapEnergyPaths

namespace Gamma.CapEnergy.Network
variable {n e : Nat}

def both (f : Port n) (s : List (Fin n)) : Int :=
  f.toEdge.w + 2 * ((if IS.Internal f.toEdge s then f.toEdge.w else 0 : Nat) : Int)

/-- If the two ports agree, avoid both. Otherwise meet the cheaper one. -/
def best (f : Port n) (s : List (Fin n)) : Bool :=
  if chosen s f.u = chosen s f.v ∧ f.a ≤ f.b then chosen s f.u else !chosen s f.u

def localFee (f : Port n) (s : List (Fin n)) (b : Bool) : Int :=
  incidence f (encode s) + charge f.a (chosen s f.u) b + charge f.b (!chosen s f.v) b

theorem local_min (f : Port n) (s : List (Fin n)) (b : Bool) :
    both f s ≤ localFee f s b ∧ localFee f s (best f s) = both f s := by
  by_cases h : f.a ≤ f.b <;> by_cases hu : f.u ∈ s <;> by_cases hv : f.v ∈ s <;> cases b <;>
    simp [localFee, incidence, best, charge, both, IS.Internal, Port.toEdge, encode,
      alternator, chosen, hu, hv, h] <;> omega

variable (N : Network n e)
def fees (x y : Row n) (z : Fin e → Bool) (t : Fin e) : Int :=
  let f := N.edge t
  incidence f x + charge f.a (x f.u f.i) (z t) + charge f.b (y f.v f.j) (z t)

theorem pair_eq (x y : Row n) (z : Fin e → Bool) :
    N.pairCost x y z = ((List.finRange e).map (N.fees x y z)).sum - reward x +
      N.H * N.pathCost x y := by
  unfold pairCost evenCost oddCost fees
  simp only [sumPlus]
  omega

theorem both_eq (s : List (Fin n)) :
    ((List.finRange e).map fun t => both (N.edge t) s).sum =
    N.baseSum + 2 * (IS.penalty N.edges s : Int) := by
  unfold baseSum edges
  induction List.finRange e with
  | nil => simp [IS.penalty]
  | cons f l ih =>
    simp only [IS.penalty, List.map_cons, List.sum_cons, both, Int.natCast_add] at *
    omega

theorem decode_fee (h : N.Valid) (x y : Row n) (z : Fin e → Bool) (t : Fin e)
    (hz : N.pathCost x y = 0) : N.fees x y z t = localFee (N.edge t) (subset x) (z t) := by
  have hl := N.path_decode h x y hz _ _ (h.left t)
  have hr := N.path_decode h x y hz _ _ (h.right t)
  simp [join, encode, alternator, h.even, h.odd] at hl hr
  simp [fees, localFee, incidence, encode, alternator, hl, hr]

theorem decode_score (h : N.Valid) (x y : Row n) (z : Fin e → Bool)
    (hz : N.pathCost x y = 0) :
    N.baseSum - IS.score N.edges (subset x) ≤ N.pairCost x y z := by
  have hm := sumMono (List.finRange e) (fun t => both (N.edge t) (subset x)) (N.fees x y z)
    (fun t _ => by rw [N.decode_fee h x y z t hz]; exact (local_min _ _ _).1)
  rw [N.both_eq] at hm
  rw [pair_eq, hz, Int.mul_zero]
  unfold IS.score reward subset at *
  omega

theorem encode_score (h : N.Valid) (s : List (Fin n)) (hs : s.Nodup) :
    N.pairCost (encode s) (encode s) (fun t => best (N.edge t) s) =
    N.baseSum - IS.score N.edges s := by
  have hf (t : Fin e) :
      N.fees (encode s) (encode s) (fun t => best (N.edge t) s) t = both (N.edge t) s := by
    rw [← (local_min _ _ false).2]
    simp [fees,localFee,encode,alternator,h.even,h.odd]
  rw [pair_eq, path_encode, Int.mul_zero, reward_encode _ hs, funext hf, both_eq]
  unfold IS.score
  omega

theorem broken_path (h : N.Valid) (x y : Row n) (z : Fin e → Bool)
    (hz : N.pathCost x y ≠ 0) : N.baseSum < N.pairCost x y z := by
  have hp := N.path_nonneg x y
  have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ N.pathCost x y by omega)
    (Int.natCast_nonneg N.H)
  rw [Int.mul_one] at hh
  have hf := nonneg_sum (List.finRange e) (N.fees x y z) (by
    intro t
    unfold fees incidence
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
      (by split <;> omega) (by split <;> omega)) (charge_nonneg _ _ _)) (charge_nonneg _ _ _))
  have hr := List.length_filter_le (fun v => x v 0) (List.finRange n)
  rw [List.length_finRange] at hr
  have := (N.scale h).1
  rw [pair_eq]
  unfold reward
  omega

theorem threshold (h : N.Valid) (k : Nat) :
    IS.HasIS N.edges k ↔ ∃ p z, N.energy p z ≤ N.bound k := by
  have hw : ∀ f ∈ N.edges, 1 ≤ f.w := by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    have := h.coeff t
    simp only [Port.toEdge]
    omega
  rw [IS.score_threshold N.edges hw]
  have hU := (N.scale h).2
  constructor
  · rintro ⟨s,hs,hk⟩
    let z := fun t => best (N.edge t) s
    refine ⟨fun v t _ => encode s v t, z, ?_⟩
    have hm := Int.mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg N.H)
    have hn := (h.small z).2
    rw [lift_upper, encode_score N h _ hs, Int.mul_sub]
    unfold bound B
    omega
  · rintro ⟨p,z,hp⟩
    apply Classical.byContradiction
    intro hno
    have hlow (x y : Row n) : N.baseSum - (k : Int) + 1 ≤ N.pairCost x y z := by
      by_cases hz : N.pathCost x y = 0
      · have hlt : ¬ (k : Int) ≤ IS.score N.edges (subset x) :=
          fun hh => hno ⟨subset x,(nodup_vertices n).filter _,hh⟩
        have := N.decode_score h x y z hz
        omega
      · have := N.broken_path h x y z hz
        omega
    have hb := N.lift_lower h p z _ hlow
    rw [Int.mul_add, Int.mul_one, Int.mul_sub] at hb
    have := (h.small z).1
    unfold bound B at hp
    omega

end Gamma.CapEnergy.Network
