import CapEnergyRound
namespace Gamma.CapEnergy.Network
variable {α : Type} {n e : Nat}

theorem nonneg_sum (l : List α) (f : α → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ (l.map f).sum := by
  have hl := sumMono l (fun _ => 0) f (fun i _ => h i)
  simpa only [sumConst, Int.mul_zero] using hl

theorem zero_terms (l : List α) (f : α → Int) (h : ∀ i, 0 ≤ f i)
    (hz : (l.map f).sum = 0) : ∀ i ∈ l, f i = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons] at hz
    have := nonneg_sum l f h
    have := h a
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · omega
    · exact ih (by omega) i hm

theorem charge_nonneg (c : Nat) (x y : Bool) : 0 ≤ charge c x y := by
  unfold charge
  split <;> omega

def join (x y : Row n) : Row n := fun v t => if t % 2 = 0 then x v t else y v t

def encode (s : List (Fin n)) : Row n := fun v t => alternator (chosen s v) t

def subset (x : Row n) : List (Fin n) := (List.finRange n).filter fun v => x v 0

@[simp] theorem chosen_subset (x : Row n) (v : Fin n) :
    chosen (subset x) v = x v 0 := by simp [chosen, subset]

theorem reward_encode (s : List (Fin n)) (hs : s.Nodup) :
    reward (encode s) = (s.length : Int) := by
  have hd : (subset (encode s)).Nodup := (nodup_vertices n).filter _
  have pp : (subset (encode s)).Perm s := by
    apply List.perm_iff_count.mpr
    intro v
    rw [hd.count, hs.count]
    simp [subset, encode, alternator, chosen]
  exact congrArg (fun a : Nat => (a : Int)) pp.length_eq

theorem alternator_step (b : Bool) (t : Nat) :
    alternator b (t+1) = !alternator b t := by
  unfold alternator
  split <;> split <;> first | omega | simp

variable (N : Network n e)
theorem link_join (x y : Row n) (v : Fin n) (t : Nat) :
    N.link x y v t = charge (N.contact v t) (join x y v t) (join x y v (t+1)) := by
  by_cases h : t % 2 = 0
  · simp [link, join, h, show (t+1) % 2 ≠ 0 by omega]
  · simp [link, join, h, show (t+1) % 2 = 0 by omega]

theorem path_nonneg (x y : Row n) : 0 ≤ N.pathCost x y := by
  apply nonneg_sum
  intro v
  apply nonneg_sum
  intro t
  rw [link_join]
  exact charge_nonneg _ _ _

theorem path_encode (s : List (Fin n)) :
    N.pathCost (encode s) (encode s) = 0 := by
  have hz (v : Fin n) (t : Nat) : N.link (encode s) (encode s) v t = 0 := by
    rw [link_join]
    simp [join, encode, charge, alternator_step]
  simp only [pathCost, show ∀ v, N.link (encode s) (encode s) v = fun _ => 0 from fun v => funext (hz v), sumConst, Int.mul_zero]

theorem path_decode (h : N.Valid) (x y : Row n) (hz : N.pathCost x y = 0)
    (v : Fin n) (t : Nat) (ht : t ≤ N.last v) :
    join x y v t = encode (subset x) v t := by
  have hn (w : Fin n) (i : Nat) : 0 ≤ N.link x y w i := by
    rw [link_join]
    exact charge_nonneg _ _ _
  have hw := zero_terms _ (fun w =>
    ((List.range (N.last w)).map (N.link x y w)).sum)
      (fun w => nonneg_sum _ _ (hn w)) hz v (mem_vertices v)
  induction t with
  | zero => simp [join, encode, alternator]
  | succ t ih =>
    have hlt : t < N.last v := ht
    have hl := zero_terms _ _ (hn v) hw t (List.mem_range.mpr hlt)
    rw [link_join, charge] at hl
    have hp := h.adj v t hlt
    have hd : join x y v t ≠ join x y v (t+1) := by
      intro he
      rw [if_pos he] at hl
      omega
    have he := ih (by omega)
    unfold encode at he ⊢
    rw [alternator_step, ← he]
    cases a : join x y v t <;> cases b : join x y v (t+1) <;> simp_all

end Gamma.CapEnergy.Network
