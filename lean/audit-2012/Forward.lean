import Shared
import ForwardBlocks

/-! The forward construction of Sargsyan and Markosyan, 2012.
The input vertices have been relabeled by their positions in a source order.
The formulas use zero-based positions.  The private leaf with index k therefore
has the paper's index k+1. -/

namespace Audit2012.Forward

variable {n m t : Nat}

def number (lo : Fin m → Fin n) (t : Nat) : Node n t m → Nat
  | .sink i => sinkPos lo t i
  | .leaf i k => leafPos lo t i k
  | .edge e => edgePos lo t e

def owner (lo : Fin m → Fin n) : Node n t m → Fin n
  | .sink i | .leaf i _ => i
  | .edge e => lo e

def slot (lo : Fin m → Fin n) : Node n t m → Nat
  | .sink i => t + degree lo i.val
  | .leaf _ k => t-1-k.val
  | .edge e => t + serial lo e

theorem number_eq (lo : Fin m → Fin n) (v : Node n t m) :
    number lo t v = start lo t (owner lo v).val + slot lo v := by
  cases v <;> simp [number,owner,slot,sinkPos,leafPos,edgePos,Nat.add_assoc]

private theorem slot_bound (lo : Fin m → Fin n) (v : Node n t m) :
    slot lo v < t+degree lo (owner lo v).val+1 := by
  cases v with
  | sink i => simp [slot,owner]
  | leaf i k => simp only [slot,owner]; have := k.isLt; omega
  | edge e => simp only [slot,owner]; have := serial_lt lo e; omega

private theorem number_bounds (lo : Fin m → Fin n) (v : Node n t m) :
    start lo t (owner lo v).val ≤ number lo t v ∧
    number lo t v < start lo t ((owner lo v).val+1) := by
  rw [number_eq,start_step]
  have := slot_bound lo v
  omega

theorem canonical_bounded (lo : Fin m → Fin n) (t : Nat) (v : Node n t m) :
    number lo t v < n*(t+1)+m := by
  have h := Nat.lt_of_lt_of_le (number_bounds lo v).2
    (start_mono lo t (j:=n) (owner lo v).isLt)
  simpa [start,before_last,Nat.mul_comm] using h

private theorem block_order (lo : Fin m → Fin n) {u v : Node n t m}
    (h : owner lo u < owner lo v) : number lo t u < number lo t v := by
  exact Nat.lt_of_lt_of_le (number_bounds lo u).2
    (Nat.le_trans (start_mono lo t (i := (owner lo u).val+1) h) (number_bounds lo v).1)

private theorem identify (lo : Fin m → Fin n) {u v : Node n t m}
    (h : owner lo u = owner lo v) (hh : slot lo u = slot lo v) : u = v := by
  cases u <;> cases v <;> simp only [owner,slot] at h hh
  case sink.sink => exact congrArg Node.sink h
  case sink.leaf a b k => have := k.isLt; omega
  case sink.edge a e => rw [h] at hh; have := serial_lt lo e; omega
  case leaf.sink a k b => have := k.isLt; omega
  case leaf.leaf a k b l =>
    have hkl : k=l := Fin.ext (by have := k.isLt; have := l.isLt; omega)
    rw [h,hkl]
  case leaf.edge a k e => have := k.isLt; omega
  case edge.sink e b => rw [← h] at hh; have := serial_lt lo e; omega
  case edge.leaf e a k => have := k.isLt; omega
  case edge.edge e f => exact congrArg Node.edge (serial_inj lo h (by omega))

theorem canonical_injective (lo : Fin m → Fin n) (t : Nat) {u v : Node n t m}
    (he : number lo t u = number lo t v) : u=v := by
  have h : owner lo u = owner lo v := by
    apply Fin.ext
    rcases Nat.lt_trichotomy (owner lo u).val (owner lo v).val with a|a|a
    · have := block_order lo (u:=u) (v:=v) a; omega
    · exact a
    · have := block_order lo (u:=v) (v:=u) a; omega
  rw [number_eq,number_eq,h] at he
  exact identify lo h (by omega)

theorem canonical_valid (lo hi : Fin m → Fin n) (t : Nat) (ord : ∀ e, lo e < hi e) :
    Valid lo hi (number lo t) where
  inj := canonical_injective lo t
  leaf_lt i k := by
    have h := leaf_distance lo t i k
    change leafPos lo t i k < sinkPos lo t i
    omega
  edge_lo e := by
    change start lo t (lo e).val + t + serial lo e <
      start lo t (lo e).val + t + degree lo (lo e).val
    have := serial_lt lo e
    omega
  edge_hi e := block_order lo (u:=.edge e) (v:=.sink (hi e)) (ord e)

private theorem index_exists {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (hd : l.Nodup) (i : Nat) (hi : i < l.length) :
    ∃ a ∈ l, l.idxOf a = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => exact ⟨a,by simp,by simp⟩
    | succ i =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
      obtain ⟨b,hb,hr⟩ := ih ht i (by simpa using hi)
      have hab : a ≠ b := fun h => hn (h ▸ hb)
      exact ⟨b,by simp [hb],by simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr hab,hr]⟩

private theorem slots_filled (lo : Fin m → Fin n) (t : Nat) (i : Fin n)
    (r : Nat) (hr : r ≤ t+degree lo i.val) :
    ∃ v : Node n t m, owner lo v = i ∧ slot lo v = r := by
  by_cases hl : r<t
  · let k : Fin t := ⟨t-1-r,by omega⟩
    exact ⟨.leaf i k,rfl,by simp only [slot,k]; omega⟩
  by_cases he : r < t + degree lo i.val
  · have hd : (List.finRange m).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      simp [Fin.ext_iff]
      omega
    obtain ⟨e,hm,hs⟩ := index_exists (owned lo i.val) (hd.filter _) (r-t)
      (show r-t < degree lo i.val by omega)
    have hoe : lo e = i := Fin.ext (of_decide_eq_true (List.mem_filter.mp hm).2)
    refine ⟨.edge e,hoe,?_⟩
    simp only [slot,serial,hoe,hs]
    omega
  · exact ⟨.sink i,rfl,by simp only [slot]; omega⟩

private theorem prefix_filled (lo : Fin m → Fin n) (t : Nat) (b : Nat) (hb : b≤n)
    (r : Nat) (hr : r < start lo t b) : ∃ v : Node n t m, number lo t v = r := by
  induction b with
  | zero => simp [start,before_zero] at hr
  | succ b ih =>
    by_cases h : r < start lo t b
    · exact ih (by omega) h
    · let i : Fin n := ⟨b,by omega⟩
      rw [start_step] at hr
      obtain ⟨v,ho,hs⟩ := slots_filled lo t i (r-start lo t b)
        (show r-start lo t b ≤ t+degree lo b by omega)
      refine ⟨v,?_⟩
      rw [number_eq,ho,hs]
      change start lo t b + (r-start lo t b) = r
      omega

/-- Every label of the full output range occurs, including on empty inputs. -/
theorem canonical_onto (lo : Fin m → Fin n) (t : Nat) (r : Nat)
    (hr : r < n*(t+1)+m) : ∃ v : Node n t m, number lo t v = r := by
  exact prefix_filled lo t n (Nat.le_refl _) r (by simpa [start,before_last,Nat.mul_comm] using hr)

private theorem sum_last (f : Nat → Nat) (b : Nat) :
    (sumF fun i : Fin (b+1) => f i.val) = (sumF fun i : Fin b => f i.val) + f b := by
  simp [sumF,List.finRange_succ_last,List.map_map,Function.comp_def]

private theorem degree_sum_aux (lo : Fin m → Fin n) (b : Nat) :
    (sumF fun i : Fin b => degree lo i.val) = before lo b := by
  induction b with
  | zero => simp [sumF,before_zero]
  | succ b ih => rw [sum_last, ih, before_succ]

theorem degree_sum (lo : Fin m → Fin n) :
    (sumF fun i : Fin n => degree lo i.val) = m := by rw [degree_sum_aux,before_last]

private theorem tri_step (b : Nat) : tri (b+1) = tri b + (b+1) := by
  unfold tri
  have h : (b+1)*(b+1+1) = b*(b+1) + 2*(b+1) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm]
    omega
  omega

private theorem row (p b : Nat) :
    (sumF fun k : Fin b => k.val+1+p) = tri b + b*p := by
  induction b with
  | zero => simp [sumF,tri]
  | succ b ih => rw [sum_last (fun k => k+1+p), ih, tri_step, Nat.succ_mul]; omega

private theorem affine (l : List α) (f : α → Nat) (a b : Nat) :
    (l.map (fun x => a + b*f x)).sum = l.length*a + b*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add,ih]
    omega

private theorem sum_le (l : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => exact Nat.add_le_add (h x) ih

theorem private_exact (lo : Fin m → Fin n) (t : Nat) :
    (sumF fun i => sumF fun k => number lo t (.sink i) - number lo t (.leaf i k)) =
      n*tri t + t*m := by
  simp only [number,leaf_distance,row]
  have h := affine (List.finRange n) (fun i => degree lo i.val) (tri t) t
  change (sumF fun i : Fin n => tri t + t*degree lo i.val) =
    (List.finRange n).length * tri t + t*(sumF fun i : Fin n => degree lo i.val) at h
  simpa only [List.length_finRange,degree_sum] using h

theorem canonical_bound (lo hi : Fin m → Fin n) (t : Nat) (ord : ∀ e, lo e < hi e) :
    rawCost lo hi (number lo t) ≤ n*tri t + t*m + (t+1)*span lo hi + 2*m^2 := by
  unfold rawCost
  rw [private_exact]
  have h := sum_le (List.finRange m) _ _ (fun e => edge_distance_bound lo hi t e (ord e))
  have h' := affine (List.finRange m) (fun e => (hi e).val-(lo e).val) (2*m) (t+1)
  have z : m*(2*m) = 2*m^2 := by simp [Nat.pow_two,Nat.mul_comm,Nat.mul_assoc]
  simp only [List.length_finRange,z] at h'
  change (sumF fun e => 2*m+(t+1)*((hi e).val-(lo e).val)) =
    2*m^2 + (t+1)*span lo hi at h'
  simp only [Nat.add_comm ((t+1)*_) (2*m)] at h
  change _ + sumF _ ≤ _
  change (sumF _) ≤ (sumF _) at h
  rw [h'] at h
  simp only [number]
  omega

end Audit2012.Forward
