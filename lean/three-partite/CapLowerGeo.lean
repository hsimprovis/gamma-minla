import CapLower
import CapUpperGeo

/-! The appended triangle obstructs a two-coloring of the crossings.
The geometric hypotheses refer to the individual jobs, so the proof
can use any available copy at each short position. -/
namespace Cap.Windows
open Gamma.CapEnergy
variable {m d n e R : Nat} {W : Windows m d} {N : Network n e}

/-- Three edges on three ordered vertices, directed from left to right. -/
def Triangle (N : Network n e) : Prop :=
  ∃ f g h, (N.edge f).v = (N.edge g).u ∧
    (N.edge f).u = (N.edge h).u ∧ (N.edge g).v = (N.edge h).v

namespace Geo
variable (G : Geo W N R)

private theorem neighbors {i j : Fin m} {v : Fin n} {t : Nat}
    (hi : G.job i = .inl (v,t)) (hj : G.job j = .inl (v,t+1)) :
    W.cross i j := by
  obtain ⟨_, ai, bi⟩ := G.short _ _ _ hi
  obtain ⟨_, aj, bj⟩ := G.short _ _ _ hj
  rw [cross, ai, bi, aj, bj]
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.mul_lt_mul_of_pos_right _ G.pos <;> omega

private theorem contacts {i j z : Fin m} {f : Fin e}
    (hi : G.job i = .inl ((N.edge f).u, (N.edge f).i))
    (hj : G.job j = .inl ((N.edge f).v, (N.edge f).j))
    (hz : G.job z = .inr f) :
    W.cross i z ∧ W.cross z j := by
  obtain ⟨ti, ai, bi⟩ := G.short _ _ _ hi
  obtain ⟨_, aj, bj⟩ := G.short _ _ _ hj
  obtain ⟨az, bz⟩ := G.long _ _ hz
  have := G.blocks _ _ (G.forward f)
  simp only [cross, ai, bi, aj, bj, az, bz]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    apply Nat.mul_lt_mul_of_pos_right _ G.pos <;> omega

private theorem pathColor
    (hs : ∀ v t, t ≤ N.last v → ∃ i, G.job i = .inl (v,t))
    (c : Fin m → Bool) (hc : ∀ i j, W.cross i j → c i ≠ c j)
    {v : Fin n} {x : Fin m} (hx : G.job x = .inl (v,0))
    {t : Nat} {j : Fin m} (hj : G.job j = .inl (v,t))
    (origin : t = 0 → x = j) :
    c j = alternator (c x) t := by
  induction t generalizing j with
  | zero => simp [alternator, origin rfl]
  | succ t ih =>
    obtain ⟨bound, _⟩ := G.short _ _ _ hj
    have prev : ∃ i, G.job i = .inl (v,t) ∧ (t = 0 → x = i) := by
      by_cases h : t = 0
      · exact ⟨x, h.symm ▸ hx, fun _ => rfl⟩
      obtain ⟨i,hi⟩ := hs v t (by omega)
      exact ⟨i,hi,fun eq => (h eq).elim⟩
    obtain ⟨i,hi,h0⟩ := prev
    have ne := hc _ _ (G.neighbors hi hj)
    rw [ih hi h0] at ne
    unfold alternator at ne ⊢
    by_cases h : t % 2 = 0
    · simp [h, show (t+1)%2 ≠ 0 by omega] at ne ⊢
      cases a : c x <;> cases b : c j <;> simp_all
    · simp [h, show (t+1)%2 = 0 by omega] at ne ⊢
      cases a : c x <;> cases b : c j <;> simp_all

private theorem edgeColor (valid : N.Valid)
    (hs : ∀ v t, t ≤ N.last v → ∃ i, G.job i = .inl (v,t))
    (hl : ∀ f, ∃ i, G.job i = .inr f)
    (c : Fin m → Bool) (hc : ∀ i j, W.cross i j → c i ≠ c j)
    (f : Fin e) {x y : Fin m}
    (hx : G.job x = .inl ((N.edge f).u,0))
    (hy : G.job y = .inl ((N.edge f).v,0)) :
    c x ≠ c y := by
  have left : ∃ i, G.job i = .inl ((N.edge f).u,(N.edge f).i) ∧
      ((N.edge f).i = 0 → x = i) := by
    by_cases h : (N.edge f).i = 0
    · exact ⟨x, by simpa [h] using hx, fun _ => rfl⟩
    obtain ⟨i,hi⟩ := hs _ _ (valid.left f)
    exact ⟨i,hi,fun eq => (h eq).elim⟩
  obtain ⟨i,hi,h0⟩ := left
  obtain ⟨j,hj⟩ := hs _ _ (valid.right f)
  obtain ⟨z,hz⟩ := hl f
  obtain ⟨h₁,h₂⟩ := G.contacts hi hj hz
  have a := hc _ _ h₁
  have b := hc _ _ h₂
  have odd := valid.odd f
  rw [G.pathColor hs c hc hx hi h0] at a
  rw [G.pathColor hs c hc hy hj (by omega)] at b
  simp [alternator, valid.even f, odd] at a b
  cases u : c x <;> cases v : c y <;> cases w : c z <;> simp_all

theorem nonBipartite_of_triangle (valid : N.Valid)
    (hs : ∀ v t, t ≤ N.last v → ∃ i, G.job i = .inl (v,t))
    (hl : ∀ f, ∃ i, G.job i = .inr f) (ht : Triangle N) :
    W.NonBipartite := by
  intro c
  apply Classical.byContradiction
  intro h
  have hc : ∀ i j, W.cross i j → c i ≠ c j := fun i j hij he => h ⟨i,j,hij,he⟩
  obtain ⟨f,g,k,fg,fk,gk⟩ := ht
  obtain ⟨x,hx⟩ := hs (N.edge f).u 0 (Nat.zero_le _)
  obtain ⟨y,hy⟩ := hs (N.edge f).v 0 (Nat.zero_le _)
  obtain ⟨z,hz⟩ := hs (N.edge g).v 0 (Nat.zero_le _)
  have xy := G.edgeColor valid hs hl c hc f hx hy
  have yz := G.edgeColor valid hs hl c hc g (x := y) (by rwa [← fg]) hz
  have xz := G.edgeColor valid hs hl c hc k (x := x) (y := z) (by rwa [← fk]) (by rwa [← gk])
  cases a : c x <;> cases b : c y <;> cases s : c z <;> simp_all

end Geo
end Cap.Windows
