import ReverseCount
namespace Audit2012.Charge

private theorem sepNodup {α : Type} {as bs : List α} (ha : as.Nodup) (hb : bs.Nodup)
    (hne : ∀ a ∈ as, ∀ b ∈ bs, a ≠ b) : (as++bs).Nodup := List.pairwise_append.mpr ⟨ha,hb,hne⟩

private theorem blockLeaves (xs : List (Fin n)) (hx : xs.Nodup) :
    (xs.flatMap (fun i => (List.finRange t).map (@Node.leaf n t m i))).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons]
    apply sepNodup (posNodup (finNodup t) _ (fun he => (Node.leaf.inj he).2)) (ih hd)
    intro a ha b hb he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hb
    exact hn ((Node.leaf.inj he).1 ▸ hj)

private def pvNodes (n t m : Nat) (i : Fin n) : List (Node n t m) :=
  (List.finRange t).map (Node.leaf i) ++ (List.finRange m).map Node.edge

private def edNodes (n t m : Nat) : List (Node n t m) :=
  (List.finRange n).map Node.sink ++ (List.finRange n).flatMap
    (fun i => (List.finRange t).map (Node.leaf i))

private theorem nodup_pv (i : Fin n) : (pvNodes n t m i).Nodup := by
  apply sepNodup (posNodup (finNodup _) _ (fun he => (Node.leaf.inj he).2))
    (posNodup (finNodup _) _ Node.edge.inj)
  intro a ha b hb
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
  simp

private theorem nodup_ed (n t m : Nat) : (edNodes n t m).Nodup := by
  apply sepNodup (posNodup (finNodup _) _ Node.sink.inj) (blockLeaves _ (finNodup _))
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
  simp

variable {n t m : Nat} (lo hi : Fin m → Fin n) (p : Node n t m → Nat)

def inBand (i : Fin n) (e : Fin m) := (lo e).val ≤ i.val ∧ i.val ≤ (hi e).val
  deriving Decidable
def leftC (i : Fin n) (k : Fin t) (e : Fin m) :=
  bit (inBand lo hi i e ∧ (p (.leaf i k)) < (p (.edge e)))
def rightC (e : Fin m) (i : Fin n) (k : Fin t) :=
  bit (inBand lo hi i e ∧ (p (.edge e)) < (p (.leaf i k)))
def anchorC (e : Fin m) (i : Fin n) := bit ((lo e).val ≤ i.val ∧ i.val < (hi e).val)
def peerC (i : Fin n) (k j : Fin t) := bit ((p (.leaf i k)) < (p (.leaf i j)))

variable (h : Valid lo hi p)
variable (ordered : ∀ i j : Fin n, i.val < j.val → (p (.sink i)) < (p (.sink j)))

private theorem weak {f : Fin n → Nat} (h : ∀ i j : Fin n, i.val<j.val → f i<f j)
    {i j : Fin n} (hh : i.val ≤ j.val) : f i ≤ f j := by
  rcases Nat.lt_or_eq_of_le hh with hl | he
  · exact Nat.le_of_lt (h _ _ hl)
  · exact Nat.le_of_eq (congrArg f (Fin.ext he))

include h ordered in
theorem leaf_pack (i : Fin n) (k : Fin t) :
    1 + sumF (peerC p i k) + sumF (leftC lo hi p i k) ≤ (p (.sink i)) - (p (.leaf i k)) := by
  let B := interior ((p (.leaf i k))) ((p (.sink i)))
  have hw := window_bound (posNodup (nodup_pv (m:=m) (t:=t) i) p h.inj) ((p (.leaf i k))) ((p (.sink i)))
  rw [Smap] at hw
  change S (pvNodes n t m i) (fun u => B (p u)) ≤ _ at hw
  simp only [pvNodes,Sappend,Smap] at hw
  have hh := Fmono (f:=peerC p i k) (g:=fun j => B ((p (.leaf i j)))) (fun j => by
    have := h.leaf_lt i j
    simp only [peerC,B,interior,bit]
    split <;> split <;> omega)
  have he := Fmono (f:=leftC lo hi p i k) (g:=fun e => B ((p (.edge e)))) (fun e => by
    simp only [leftC,inBand,B,interior,bit]
    have hz := h.edge_lo e
    split
    · rename_i hx
      have hm := weak ordered hx.1.1
      split <;> omega
    · omega)
  have hu := h.leaf_lt i k
  change sumF (fun j => B ((p (.leaf i j)))) + sumF (fun e => B ((p (.edge e)))) ≤ _ at hw
  omega

include h ordered in
theorem edge_pack (e : Fin m) :
    2 + sumF (anchorC lo hi e) + (sumF fun i => sumF (rightC lo hi p e i)) ≤
      ((p (.sink (lo e))) - (p (.edge e))) + ((p (.sink (hi e))) - (p (.edge e))) := by
  let B := interior ((p (.edge e))) ((p (.sink (hi e))))
  have hw := window_bound (posNodup (nodup_ed n t m) p h.inj) ((p (.edge e))) ((p (.sink (hi e))))
  rw [Smap] at hw
  change S (edNodes n t m) (fun u => B (p u)) ≤ _ at hw
  simp only [edNodes,Sappend,Smap,Sflat] at hw
  have hh := Fmono (f:=anchorC lo hi e) (g:=fun i => B ((p (.sink i)))) (fun i => by
    simp only [anchorC,B,interior,bit]
    have hz := h.edge_lo e
    split
    · rename_i hx
      have hm := weak ordered hx.1
      have hf := ordered _ _ hx.2
      split <;> omega
    · omega)
  have he := Fmono (f:=fun i => sumF (rightC lo hi p e i))
      (g:=fun i => sumF (fun k => B ((p (.leaf i k))))) (fun i => Fmono (fun k => by
        have hv := h.leaf_lt i k
        simp only [rightC,inBand,B,interior,bit]
        split
        · rename_i hx
          have hm := weak ordered hx.1.2
          split <;> omega
        · omega))
  have h₁ := h.edge_lo e
  have h₂ := h.edge_hi e
  change sumF (fun i => B ((p (.sink i)))) + (sumF fun i => sumF fun k => B ((p (.leaf i k)))) ≤ _ at hw
  omega

end Audit2012.Charge
