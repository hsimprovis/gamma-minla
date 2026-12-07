import Counting

namespace Gamma.Transfer.Counting

def InjOn (A : Nat) (g : Nat → Nat) := ∀ i j, i<A → j<A → g i=g j → i=j

theorem symmetric_counts (f : Frame) (hs : InjOn f.A f.src) (ht : InjOn f.A f.snk) :
    sumN f.A (fun i => before f (f.src i) f.A) +
    sumN f.A (fun i => after f (f.snk i) f.A) = f.A*(f.A-1) := by
  have h₁ := twice_before_aux f.src f.A hs
  have h₂ := twice_before_aux f.snk f.A ht
  rw [before_after f.snk f.A] at h₂
  unfold before after
  omega

theorem regular_skeleton (f : Frame) (hs : InjOn f.A f.src) (ht : InjOn f.A f.snk) :
    total (stem f) (outer f) = f.A^3-f.A^2 := by
  have h₁ (i : Nat) (hi : i < f.A) : after f (f.src i) f.A = f.A :=
    count_all (fun j hj => f.separated i j hi hj)
  have h₂ (i : Nat) (hi : i < f.A) : before f (f.snk i) f.A = f.A :=
    count_all (fun j hj => f.separated j i hj hi)
  unfold outer
  rw [total_append,total_map,total_map]
  change sumN f.A _ + sumN f.A _ = _
  rw [sumN_congr (f:=fun i => stem f (f.src i)) (g:=fun i => f.A * before f (f.src i) f.A)
        (fun i hi => by simp [stem_eq, h₁ i hi, Nat.mul_comm]),
      sumN_congr (f:=fun i => stem f (f.snk i)) (g:=fun i => f.A * after f (f.snk i) f.A)
        (fun i hi => by simp [stem_eq, h₂ i hi])]
  simp only [sumN, total_mul]
  rw [← Nat.mul_add]
  change f.A * (sumN f.A _ + sumN f.A _) = _
  rw [symmetric_counts f hs ht]
  rw [← Nat.mul_assoc, Nat.mul_sub]
  simp [Nat.pow_succ]

theorem one_special (f : Frame) (v : Entry) (hz : v.pt = center f.A)
    (hl : legalAt f v.pt v.pos) (hs : InjOn f.A f.src) (ht : InjOn f.A f.snk) :
    one f v = 2*f.A^2-f.A := by
  rw [hz] at hl
  have en : before f v.pos f.A = f.A := count_all hl.1
  have ex : after f v.pos f.A = f.A := count_all hl.2
  unfold one outer
  rw [stem_eq, en, ex, total_append,total_map,total_map]
  change f.A*f.A+(sumN f.A _ + sumN f.A _) = _
  have src (i : Nat) (h : i<f.A) : arm f v (f.src i) = before f (f.src i) f.A := by
    have hi := hl.1 i h
    have hn : ¬ v.pos < f.src i := by omega
    simp [arm_eq, hz, center, hi, hn]
  have snk (i : Nat) (h : i<f.A) : arm f v (f.snk i) = after f (f.snk i) f.A := by
    have hi := hl.2 i h
    have hn : ¬ f.snk i < v.pos := by omega
    simp [arm_eq, hz, center, hi, hn]
  rw [sumN_congr src,sumN_congr snk,symmetric_counts f hs ht]
  cases h : f.A with
  | zero => decide
  | succ n =>
    simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul,
      Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem two_of_order (f : Frame) (v u : Entry) (ho : v.pos < u.pos) :
    arm f v u.pos + arm f u v.pos = actual f v u := by
  have hn : ¬ u.pos < v.pos := by omega
  simp [arm_eq, ho, hn, actual, pairCount, Nat.add_comm]

theorem two_sum (f : Frame) (ms : List Entry) (ord : ms.Pairwise (fun v u => v.pos < u.pos)) :
    total (fun v => total (fun u => arm f v u.pos) ms) ms = pairs (actual f) ms := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    have h := List.pairwise_cons.mp ord
    have ez : arm f a a.pos = 0 := by simp [arm_eq]
    simp only [total, pairs, ez, Nat.zero_add, total_add, ih h.2]
    have hh := total_congr (g:=fun v => arm f a v.pos + arm f v a.pos)
      (h:=actual f a) (fun v hv => two_of_order f a v (h.1 v hv))
    rw [total_add] at hh
    omega

def mass (f : Frame) (ms : List Entry) (g : Nat → Nat → Nat) : Nat :=
  allEdges f ms g

theorem edge_add (f : Frame) (ms : List Entry) (g h : Nat → Nat → Nat) :
    allEdges f ms (fun a b => g a b + h a b) = allEdges f ms g + allEdges f ms h := by
  unfold allEdges ends incident sumN
  simp only [total_add]
  omega

theorem edge_commute (f : Frame) (ms : List Entry) (ws : List α) (g : Nat → Nat → α → Nat) :
    allEdges f ms (fun a b => total (g a b) ws) =
      total (fun w => allEdges f ms (fun a b => g a b w)) ws := by
  induction ws with
  | nil => simp [allEdges, ends, incident, total, sumN, total_const]
  | cons w ws ih => simp only [total, edge_add, ih]

theorem edge_congr {f : Frame} {ms : List Entry} {g h : Nat → Nat → Nat}
    (ss : ∀ i j, i<f.A → j<f.A → g (f.src i) (f.snk j)=h (f.src i) (f.snk j))
    (sm : ∀ v ∈ ms, ∀ i, i<v.pt.q → g (f.src i) v.pos = h (f.src i) v.pos)
    (mt : ∀ v ∈ ms, ∀ i, i<v.pt.j → g v.pos (f.snk i) = h v.pos (f.snk i)) :
    allEdges f ms g = allEdges f ms h := by
  unfold allEdges ends incident
  rw [sumN_congr (fun i hi => sumN_congr (fun j hj => ss i j hi hj))]
  congr 1
  apply total_congr
  intro v hv
  rw [sumN_congr (sm v hv),sumN_congr (mt v hv)]

def numArcs (f : Frame) (ms : List Entry) := f.A^2 + total (fun v => v.pt.q+v.pt.j) ms

theorem edge_one (f : Frame) (ms : List Entry) :
    allEdges f ms (fun _ _ => 1) = numArcs f ms := by
  simp [numArcs, allEdges, ends, incident, sumN_const, Nat.pow_succ]

def allPos (f : Frame) (ms : List Entry) := outer f ++ ms.map Entry.pos

theorem edge_triple_identity (f : Frame) (ms : List Entry) (hlegal : ∀ v ∈ ms, legalAt f v.pt v.pos)
    (bounded : ∀ v ∈ ms, v.pt.j ≤ f.A)
    (hs : InjOn f.A f.src) (ht : InjOn f.A f.snk)
    (ord : ms.Pairwise (fun v u => v.pos < u.pos))
    (hp : (allPos f ms).Perm (List.range (2*f.A+ms.length))) :
    allEdges f ms (fun a b => b-a) =
    numArcs f ms + (f.A^3-f.A^2) + total (one f) ms + pairs (actual f) ms := by
  let ws := allPos f ms
  have eq (a b : Nat) (ab : a < b) (hb : b ∈ ws) :
      b-a = 1 + total (fun w => betweenPt a w b) ws := by
    have h₁ := total_perm hp (fun w => betweenPt a w b)
    have h₂ := List.mem_range.mp (hp.mem_iff.mp hb)
    have h₃ := range_window a b (2*f.A+ms.length) (by omega)
    change _ = 1 + total (fun w => betweenPt a w b) (allPos f ms)
    rw [h₁]
    unfold betweenPt bit
    change _ = 1 + sumN _ _
    omega
  have sinkMem (i : Nat) (hi : i<f.A) : f.snk i ∈ ws := by
    simp only [ws,allPos,outer,List.mem_append,List.mem_map,List.mem_range]
    exact .inl (.inr ⟨i,hi,rfl⟩)
  have midMem (v : Entry) (hv : v ∈ ms) : v.pos ∈ ws := by
    simp only [ws,allPos,List.mem_append,List.mem_map]
    exact .inr ⟨v,hv,rfl⟩
  have vSnk (v : Entry) (hv : v ∈ ms) (i : Nat) (hi : i<v.pt.j) : f.snk i ∈ ws := by
    have := bounded v hv
    exact sinkMem _ (by omega)
  have edge := edge_congr (f:=f) (ms:=ms) (g:=fun a b => b-a)
    (h:=fun a b => 1 + total (fun w => betweenPt a w b) ws)
    (fun i j hi hj => eq _ _ (f.separated i j hi hj) (sinkMem j hj))
    (fun v hv i hi => eq _ _ ((hlegal v hv).1 i hi) (midMem v hv))
    (fun v hv i hi => eq _ _ ((hlegal v hv).2 i hi) (vSnk v hv i hi))
  rw [edge, edge_add, edge_one, edge_commute]
  change numArcs f ms + total (fun w => stem f w + total (fun v => arm f v w) ms) ws = _
  rw [total_add,total_swap]
  have ho : total (one f) ms = total (fun v => stem f v.pos) ms +
      total (fun v => total (arm f v) (outer f)) ms := total_add ms _ _
  simp only [ws,allPos,total_append,total_map,regular_skeleton f hs ht,
    total_add,two_sum f ms ord,ho]
  ac_rfl

end Gamma.Transfer.Counting
