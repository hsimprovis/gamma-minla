import CapCross

/-! Exact fees and a uniform bound on long-long charges. -/
namespace Cap.Windows.Geo
open Gamma.CapEnergy
variable {m d n e R : Nat} {W : Windows m d} {N : Network n e} (G : Geo W N R)

theorem noise_bound
    (left : ∀ f, (N.edge f).i ≤ N.last (N.edge f).u)
    (big : ∀ f, 4*G.finish f+4 ≤ N.D) (z : Fin e → Bool) :
    0 ≤ G.noise z ∧ G.noise z ≤ N.U := by
  let q (f g : Fin e) : Int :=
    if G.crosses (.inr f) (.inr g) ∧ z f = z g then G.cost (.inr f) (.inr g) else 0
  have rate (f g : Fin e) : 0 ≤ q f g ∧ q f g ≤ ((2*N.D : Nat) : Int) := by
    have := big g
    have := G.gap left g
    unfold q
    split <;> simp only [cost, lo, hi, crosses] at * <;> omega
  constructor
  · calc
      0 = sum e (fun _ => sum e (fun _ => 0)) := by simp [sconst]
      _ ≤ G.noise z := smono fun f => smono fun g => (rate f g).1
  · calc
      G.noise z ≤ sum e (fun _ => sum e (fun _ => ((2*N.D : Nat) : Int))) :=
        smono fun f => smono fun g => (rate f g).2
      _ = N.U := by
        simp only [sconst, Network.U, Nat.pow_two, Int.natCast_mul]
        ac_rfl

theorem network_valid (pos : 1 ≤ N.D)
    (even : ∀ f, (N.edge f).i % 2 = 0) (odd : ∀ f, (N.edge f).j % 2 = 1)
    (left : ∀ f, (N.edge f).i ≤ N.last (N.edge f).u)
    (right : ∀ f, (N.edge f).j ≤ N.last (N.edge f).v)
    (big : ∀ f, 4*G.finish f+4 ≤ N.D) : G.network.Valid := by
  refine ⟨pos, even, odd, left, right, ?_, fun _ _ _ => (by decide : 1 ≤ 8),
    G.noise_bound left big⟩
  intro f
  have := G.gap left f
  have := big f
  simp only [network, fee]
  omega

private theorem sameSlot {v w : Fin n} {t s : Nat}
    (ht : t ≤ N.last v) (hs : s ≤ N.last w) (eq : G.base v + t = G.base w + s) :
    v = w ∧ t = s := by
  by_cases a : v < w
  · have := G.blocks _ _ a; omega
  by_cases b : w < v
  · have := G.blocks _ _ b; omega
  have : v = w := by omega
  subst w; exact ⟨rfl, by omega⟩

theorem job_of_a_eq (hR : 3 ≤ R) (hv : G.network.Valid) (i j : Fin m)
    (h : W.a i = W.a j) : G.job i = G.job j := by
  rw [(G.endpoints i).1, (G.endpoints j).1] at h
  have eq := Nat.eq_of_mul_eq_mul_right G.pos h
  cases hi : G.job i with
  | inl p =>
    obtain ⟨v,t⟩ := p
    cases hj : G.job j with
    | inl p =>
      obtain ⟨w,s⟩ := p
      simp only [hi, hj, lo] at eq
      obtain ⟨rfl,rfl⟩ := G.sameSlot (G.short _ _ _ hi).1 (G.short _ _ _ hj).1 (by omega)
      rfl
    | inr g => simp only [hi, hj, lo] at eq; omega
  | inr f =>
    cases hj : G.job j with
    | inl p => obtain ⟨w,s⟩ := p; simp only [hi, hj, lo] at eq; omega
    | inr g =>
      simp only [hi, hj, lo, start] at eq
      have left : ∀ k, (N.edge k).i ≤ N.last (N.edge k).u := hv.left
      obtain ⟨a,b⟩ := G.sameSlot (left f) (left g) (by omega)
      by_cases hfg : f = g
      · rw [hfg]
      have := G.spaced _ _ _ f g (.inl ⟨a,b⟩) (.inl ⟨rfl, rfl⟩) hfg
      omega

end Cap.Windows.Geo
