import CountingCore
import LayoutFrames

namespace Gamma.Reduction.Layout
open Gamma.Transfer Gamma.Transfer.Counting

private theorem sum_flat (l : List α) (f : α → List β) (g : β → Nat) :
    Transfer.total g (l.flatMap f) = Transfer.total (fun x => Transfer.total g (f x)) l := by
  induction l <;> simp_all [Transfer.total,total_append]

private theorem sum_filter (l : List α) (p : α → Bool) (f : α → Nat) :
    Transfer.total f (l.filter p) = Transfer.total (fun x => if p x then f x else 0) l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases ha : p a <;> simp [ha, Transfer.total, ih]

private theorem sum_map_nat (l : List α) (f : α → Nat) :
    (l.map f).sum = Transfer.total f l := by
  induction l <;> simp_all [Transfer.total]

def matrix (g : Graph n) (p : Order n) (u v : Fin n) : Nat :=
  if g u v then pos p v-pos p u else 0

theorem cost_matrix (g : Graph n) (p : Order n) :
    cost g p = Transfer.total (fun u => Transfer.total (matrix g p u) (List.finRange n))
      (List.finRange n) := by
  simp [cost, sum_map_nat, arcs, sum_flat,total_map,sum_filter]; rfl

private theorem sumFin_eq {n : Nat} {f : Fin n → Nat} {g : Nat → Nat}
    (h : ∀ i, f i = g i.val) : Transfer.total f (List.finRange n) = sumN n g := by
  have eq : (List.finRange n).map f = (List.range n).map g := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
      exact h _
  simpa only [List.map_map, sum_map_nat] using congrArg List.sum eq

private theorem mapFin_eq {n : Nat} {f : Fin n → β} {g : Nat → β}
    (h : ∀ i, f i = g i.val) : (List.finRange n).map f = (List.range n).map g := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact h _

private theorem clipped {q A : Nat} (h : q ≤ A) (f : Nat → Nat) :
    sumN A (fun i => if i<q then f i else 0) = sumN q f := by
  induction A with
  | zero => have eq : q=0 := by omega
            simp [eq,sumN,Transfer.total]
  | succ A ih =>
    by_cases he : q=A+1
    · subst q; exact sumN_congr (fun i hi => by simp [hi])
    · rw [sumN_succ, ih (by omega)]
      simp [show ¬ A<q by omega]

theorem idx_get (p : Order n) (h : p.Nodup) (i : Nat) (hi : i<p.length) :
    pos p p[i] = i := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih =>
    cases i with
    | zero => simp [pos]
    | succ i =>
      have he : a ≠ p[i]'(by simpa using hi) := by
        intro e
        exact (List.nodup_cons.mp h).1 (e ▸ List.getElem_mem _)
      simpa [pos,List.idxOf_cons,cond_eq_if,he] using
        (ih (List.nodup_cons.mp h).2 i (by simpa using hi))

private theorem pos_map (p : Order n) (h : p.Nodup) :
    p.map (pos p) = List.range p.length := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact idx_get p h _ _

private theorem position_inj {p : Order n} (h : p.Perm (List.finRange n)) :
    ∀ a b, pos p a=pos p b → a=b := by
  intro a b eq
  have get (l : Order n) (z : Fin n) (hm : z ∈ l) :
      l[l.idxOf z]'(List.idxOf_lt_length_of_mem hm) = z := by
    induction l with
    | nil => simp at hm
    | cons a r ih =>
      by_cases e : a=z
      · simp [e]
      · simpa [List.idxOf_cons,cond_eq_if,e] using ih ((List.mem_cons.mp hm).resolve_left (Ne.symm e))
  have eq' : p.idxOf a = p.idxOf b := eq
  have ha := get p a (h.mem_iff.mpr (mem_vertices a))
  have hb := get p b (h.mem_iff.mpr (mem_vertices b))
  rw [← ha, ← hb]
  congr 1
theorem frame_injs {I : Instance} {p : Order I.size} (hp : Feasible I.graph p) :
    InjOn I.A (frame hp).src ∧ InjOn I.A (frame hp).snk := by
  constructor <;> intro i j hi hj e <;> simp only [frame,dif_pos hi,dif_pos hj] at e
  · exact congrArg Fin.val (position_inj hp.1 _ _ e)
  · have hh := congrArg Fin.val (position_inj hp.1 _ _ e)
    simp [snk] at hh
    omega

theorem numbered_positions {I : Instance} {p : Order I.size} (hp : Feasible I.graph p)
    (row : Fin (Reduction.total I.middles) → Entry)
    (hr : ∀ i, (row i).pos = pos p (mid I i))
    {ids : List (Fin (Reduction.total I.middles))} (perm : ids.Perm (List.finRange _)) :
    (allPos (frame hp) (ids.map row)).Perm (List.range (2*I.A+(ids.map row).length)) := by
  have pp := pos_map p (hp.1.nodup_iff.mpr (nodup_vertices _))
  have hrange := (hp.1.map (pos p)).symm
  rw [pp,partition_eq I,List.map_append,List.map_append] at hrange
  simp only [List.map_map,Function.comp_def] at hrange
  rw [mapFin_eq (g:=(frame hp).src) (fun i => by simp [frame,i.isLt]),
    mapFin_eq (g:=(frame hp).snk) (fun i => by simp [frame,i.isLt])] at hrange
  have idsEq : ((ids.map row).map Entry.pos).Perm
      ((List.finRange (Reduction.total I.middles)).map (fun x => pos p (mid I x))) := by
    simpa [List.map_map,Function.comp_def,hr] using perm.map (fun x => pos p (mid I x))
  have lenEq : p.length = 2*I.A+(ids.map row).length := by
    have hh := hp.1.length_eq
    have hi := perm.length_eq
    simp [Instance.size] at hh
    simp at hi ⊢
    omega
  rw [lenEq] at hrange
  exact (List.Perm.append_left _ idsEq).trans hrange

theorem cost_from_layers {I : Instance} {p : Order I.size} (hp : Feasible I.graph p)
    (s : Sides I) {ids : List (MiddleIndex I)} (perm : ids.Perm (List.finRange _))
    (hq : ∀ i, (pt I i).q ≤ I.A) (hj : ∀ i, (pt I i).j ≤ I.A) :
    cost I.graph p = allEdges (frame hp) (ids.map (entry I p s)) (fun a b => b-a) := by
  let f := frame hp
  let ss := List.finRange I.A
  let mm := List.finRange (Reduction.total I.middles)
  let sM (i : Fin I.A) (v : MiddleIndex I) :=
    if i.val < (pt I v).q then pos p (mid I v) - pos p (src I i) else 0
  let mT (v : MiddleIndex I) (i : Fin I.A) :=
    if i.val < (pt I v).j then pos p (snk I i) - pos p (mid I v) else 0
  let sT (i j : Fin I.A) := pos p (snk I j) - pos p (src I i)
  have pss : ∀ i j, matrix I.graph p (src I i) (src I j) = 0 := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins]
  have pst : ∀ i j, matrix I.graph p (src I i) (snk I j) = sT i j := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins,sT]
  have psm : ∀ i j, matrix I.graph p (src I i) (mid I j) = sM i j := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins,sM,Nat.succ_le_iff]
  have pts : ∀ i j, matrix I.graph p (snk I i) (src I j) = 0 := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins]
  have ptt : ∀ i j, matrix I.graph p (snk I i) (snk I j) = 0 := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins]
  have ptm : ∀ i j, matrix I.graph p (snk I i) (mid I j) = 0 := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins]
  have pms : ∀ i j, matrix I.graph p (mid I i) (src I j) = 0 := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins]
  have pmt : ∀ i j, matrix I.graph p (mid I i) (snk I j) = mT i j := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins,mT,Nat.succ_le_iff]
  have pmm : ∀ i j, matrix I.graph p (mid I i) (mid I j) = 0 := fun _ _ => by
    simp [matrix,Instance.graph,fromVertices,joins]
  have mat :
      cost I.graph p = Transfer.total (fun i => Transfer.total (sT i) ss) ss +
        Transfer.total (fun i => Transfer.total (sM i) mm) ss +
        Transfer.total (fun v => Transfer.total (mT v) ss) mm := by
    rw [cost_matrix,partition_eq]
    simp only [total_append,total_map,total_add,pss,pst,psm,pts,ptt,ptm,pms,pmt,pmm,
      total_const,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    rfl
  have e₁ : Transfer.total (fun i => Transfer.total (sT i) ss) ss =
      ends f (fun a b => b-a) := by
    apply sumFin_eq
    intro i
    apply sumFin_eq
    intro j
    simp [sT,frame,f,i.isLt,j.isLt]
  have e₂ (v : MiddleIndex I) : Transfer.total (fun i => sM i v) ss =
      sumN (pt I v).q (fun i => pos p (mid I v) - f.src i) := by
    rw [← clipped (hq v)]
    exact sumFin_eq (fun i => by simp [sM,f,frame,i.isLt])
  have e₃ (v : MiddleIndex I) : Transfer.total (mT v) ss =
      sumN (pt I v).j (fun i => f.snk i - pos p (mid I v)) := by
    rw [← clipped (hj v)]
    exact sumFin_eq (fun i => by simp [mT,f,frame,i.isLt])
  rw [mat,total_swap sM,e₁]
  rw [Nat.add_assoc]
  change _ = ends f _ + Transfer.total _ (ids.map _)
  rw [total_map,total_perm perm]
  simp only [incident,entry,e₂,e₃,total_add]
  rfl

theorem arrangement_cost {I : Instance} {p : Order I.size} (hp : Feasible I.graph p)
    (s : Sides I) (ids : List (MiddleIndex I)) (perm : ids.Perm (List.finRange _))
    (ord : (ids.map (entry I p s)).Pairwise (fun v u => v.pos < u.pos))
    (hq : ∀ i, (pt I i).q ≤ I.A) (hj : ∀ i, (pt I i).j ≤ I.A) :
    let f := frame hp
    let ms := ids.map (entry I p s)
    cost I.graph p = numArcs f ms + (I.A^3-I.A^2) + Transfer.total (one f) ms +
        Transfer.pairs (actual f) ms := by
  rw [cost_from_layers hp s perm hq hj]
  apply edge_triple_identity
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact mid_legal hp i (hq i) (hj i)
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact hj i
  · exact (frame_injs hp).1
  · exact (frame_injs hp).2
  · exact ord
  · exact numbered_positions hp _ (fun _ => rfl) perm

#print axioms arrangement_cost

theorem total_single_bounds {I : Instance} {p : Order I.size} (hp : Feasible I.graph p)
    (s : Sides I) (ids : List (MiddleIndex I)) (hg : Good I) :
    let isZ := fun i : MiddleIndex I => decide (pt I i = center I.A)
    let z := (ids.filter isZ).length * (2*I.A^2-I.A)
    let m := (ids.filter fun i => !(isZ i)).length
    let tot := Transfer.total (one (frame hp)) (ids.map (entry I p s))
    z ≤ tot ∧ tot ≤ z + 5*m*I.A^2 := by
  induction ids with
  | nil => simp [Transfer.total]
  | cons i ids ih =>
    have h₁ := qBound hg i
    have h₂ := jBound hg i
    have legal := mid_legal hp i h₁ h₂
    by_cases hz : pt I i = center I.A
    · have ez := one_special (frame hp) (entry I p s i) hz legal (frame_injs hp).1 (frame_injs hp).2
      change one (frame hp) (entry I p s i) = 2*I.A^2-I.A at ez
      simp [Transfer.total, hz, Nat.add_mul, ez]
      dsimp only at ih
      omega
    · have eb := one_bound (frame hp) (entry I p s i) h₁ h₂
      change one (frame hp) (entry I p s i) ≤ 5*I.A^2 at eb
      simp [Transfer.total, hz, Nat.add_mul, Nat.mul_add]
      dsimp only at ih
      omega

end Gamma.Reduction.Layout
