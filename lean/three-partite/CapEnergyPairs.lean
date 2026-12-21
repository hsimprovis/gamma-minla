import CapEnergyUnary

namespace Cap.Windows.Geo
open Gamma.CapEnergy Gamma.CapEnergy.Network
variable {m d n e R last : Nat} {W : Windows m d} {N : Network n e} (G : Geo W N R)

def interaction (q r : Tagged n e) : Int :=
  if G.crosses q.1 r.1 ∧ q.2 = r.2 then G.cost q.1 r.1 else 0

theorem pair_tag (h : G.L = 1) (x : Fin m → Bool) (i j : Fin m) :
    W.pair x i j = G.interaction (G.tag x i) (G.tag x j) := by
  simp only [pair,interaction,tag,G.cross_iff,G.coeff_of_one h]

def fromLeft (p : N.Bits) (z : Fin e → Bool) (i : Fin N.H) (f : Fin e) :=
  charge (G.fee f) (p (N.edge f).u (N.edge f).i i) (z f)
def toRight (p : N.Bits) (z : Fin e → Bool) (i : Fin N.H) (f : Fin e) :=
  charge (G.fee f) (p (N.edge f).v (N.edge f).j i) (z f)

variable {G} (E : G.Enumeration last)
include E

theorem short_long_sum (hv : G.network.Valid) (p : N.Bits) (z : Fin e → Bool)
    (i : Fin N.H) (f : Fin e) :
    block last (fun v t => G.interaction (sf (N:=N) p v t i) (lf z f)) =
      G.fromLeft p z i f := by
  have hl : (N.edge f).i ≤ N.last (N.edge f).u := hv.left f
  have hc (v : Fin n) (t : Nat) (ht : t ≤ last) :
      G.crosses (.inl (v,t)) (.inr f) ↔ v = (N.edge f).u ∧ t = (N.edge f).i :=
    G.corrected.short_long hv (show t ≤ N.last v by rw [E.uniform]; exact ht) f
  have he : G.cost (.inl ((N.edge f).u,(N.edge f).i)) (.inr f) = G.fee f :=
    G.corrected.cost_short_long hv f
  rw [E.uniform] at hl
  rw [bsingle (N.edge f).u _ hl]
  · simp [interaction,sf,lf,fromLeft,charge,hc _ _ hl,he]
  · intro w s hs hn; simp [interaction,sf,lf,hc w s hs,hn]

theorem long_short_sum (hv : G.network.Valid) (p : N.Bits) (z : Fin e → Bool)
    (i : Fin N.H) (f : Fin e) :
    block last (fun v t => G.interaction (lf z f) (sf (N:=N) p v t i)) =
      G.toRight p z i f := by
  have hl : (N.edge f).j ≤ N.last (N.edge f).v := hv.right f
  have hc (v : Fin n) (t : Nat) (ht : t ≤ last) :
      G.crosses (.inr f) (.inl (v,t)) ↔ v = (N.edge f).v ∧ t = (N.edge f).j :=
    G.corrected.long_short hv (show t ≤ N.last v by rw [E.uniform]; exact ht) f
  have he : G.cost (.inr f) (.inl ((N.edge f).v,(N.edge f).j)) = G.fee f :=
    G.corrected.cost_long_short hv f
  rw [E.uniform] at hl
  rw [bsingle (N.edge f).v _ hl]
  · simp [interaction,sf,lf,toRight,charge,hc _ _ hl,he,eq_comm]
  · intro w s hs hn; simp [interaction,sf,lf,hc w s hs,hn]

theorem successor_sum (p : N.Bits) (i j : Fin N.H) (v : Fin n) (t : Nat) (ht : t ≤ last) :
    block last (fun w s =>
      G.interaction (sf (N:=N) p v t i) (sf (N:=N) p w s j)) =
      if t < last then charge 8 (p v t i) (p v (t+1) j) else 0 := by
  have hc (w : Fin n) (s : Nat) (hs : s ≤ last) :
      G.crosses (.inl (v,t)) (.inl (w,s)) ↔ v = w ∧ s = t+1 :=
    G.short_short (by rw [E.uniform]; exact ht) (by rw [E.uniform]; exact hs)
  split
  next h =>
    rw [bsingle v (t+1) h]
    · simp [interaction,sf,hc v _ h,G.cost_short_short,charge]
    · intro w s hs hn
      have hne : ¬(v = w ∧ s = t+1) := by grind
      simp [interaction,sf,hc w s hs,hne]
  next h =>
    rw [← bzero (n:=n) (last:=last)]
    apply bcongr
    intro w s hs
    have hne : s ≠ t+1 := by omega
    simp [interaction,sf,hc w s hs,hne]

omit E in
theorem truncate (F : Nat → Int) :
    tot (List.range (last+1)) (fun t => if t < last then F t else 0) =
    tot (List.range last) F := by
  rw [List.range_succ]
  have zero (l : List Int) : (l ++ [0]).sum = l.sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [tot,List.map_append,List.map_singleton,zero,
    Nat.lt_irrefl, ↓reduceIte]
  exact tcongr fun t ht => if_pos (List.mem_range.mp ht)

theorem short_short_sum (p : N.Bits) :
    sum N.H (fun i => block last (fun v t =>
      sum N.H (fun j => block last (fun w s =>
        G.interaction (sf (N:=N) p v t i) (sf (N:=N) p w s j))))) =
    sum N.H (fun i => sum N.H (fun j =>
      G.network.pathCost (N.row p i) (N.row p j))) := by
  have part (i : Fin N.H) :
      block last (fun v t => sum N.H (fun j => block last (fun w s =>
        G.interaction (sf (N:=N) p v t i) (sf (N:=N) p w s j)))) =
      sum n (fun v => tot (List.range (N.last v)) (fun t =>
        sum N.H (fun j => charge 8 (p v t i) (p v (t+1) j)))) := by
    apply scongr
    intro v
    rw [E.uniform,← truncate (last:=last)]
    apply tcongr
    intro t ht
    have ht' := Nat.le_of_lt_succ (List.mem_range.mp ht)
    simp only [successor_sum E p i _ v t ht']
    split <;> simp_all only [sconst,Int.mul_zero]
  rw [scongr part]
  change _ = sum N.H (fun i => sum N.H (fun j => sum n (fun v =>
    tot (List.range (N.last v)) (G.network.link (N.row p i) (N.row p j) v))))
  rw [sswap]
  conv => rhs; arg 2; ext i; rw [sswap]
  rw [sswap (fun i v => sum N.H fun j =>
    tot (List.range (N.last v)) (G.network.link (N.row p i) (N.row p j) v))]
  apply scongr
  intro v
  unfold sum
  rw [tswap]
  conv => rhs; arg 2; ext i; rw [tswap]
  rw [tswap (List.finRange N.H) (List.range (N.last v))]
  apply tcongr
  intro t _
  by_cases h : t % 2 = 0
  · simp [link,h,network,row]
  · rw [tswap]
    simp [link,h,network,row]

end Cap.Windows.Geo
