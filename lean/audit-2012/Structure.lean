import Shared

namespace Audit2012.Gadget

variable {n t m : Nat}

def terminals (n t m : Nat) : List (Node n t m) := (List.finRange n).map .sink
def privateRow (n t m : Nat) (i : Fin n) : List (Node n t m) := (List.finRange t).map (.leaf i)
def privateNodes (n t m : Nat) := (List.finRange n).flatMap (privateRow n t m)
def edgeNodes (n t m : Nat) : List (Node n t m) := (List.finRange m).map .edge
def vertices (n t m : Nat) := terminals n t m ++ (privateNodes n t m ++ edgeNodes n t m)

def successors (a b : Fin m → Fin n) : Node n t m → List (Node n t m)
  | .sink _ => []
  | .leaf i _ => [.sink i]
  | .edge e => [.sink (a e), .sink (b e)]

def Arc (a b : Fin m → Fin n) (u v : Node n t m) : Prop := v ∈ successors a b u

def arcs (a b : Fin m → Fin n) (t : Nat) : List (Node n t m × Node n t m) :=
  (vertices n t m).flatMap fun u => (successors a b u).map fun v => (u,v)

private theorem fin_mem (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp [Fin.ext_iff]; omega

private theorem map_nd (l : List α) (h : l.Nodup) (f : α → β) (inj : ∀ x y, f x = f y → x=y) :
    (l.map f).Nodup := List.pairwise_map.mpr (h.imp fun hn eq => hn (inj _ _ eq))

theorem vertex_mem (u : Node n t m) : u ∈ vertices n t m := by
  cases u <;> simp [vertices,terminals,privateNodes,privateRow,edgeNodes,fin_mem,
    List.mem_flatMap]

theorem vertices_nodup (n t m : Nat) : (vertices n t m).Nodup := by
  have hn : (privateNodes n t m).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => map_nd _ (fin_nodup _) _ (by simp), ?_⟩
    apply (fin_nodup n).imp
    intro i j hij x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp [hij]
  apply List.nodup_append.mpr
  refine ⟨map_nd _ (fin_nodup _) _ (by simp),List.nodup_append.mpr
    ⟨hn, map_nd _ (fin_nodup _) _ (by simp), ?_⟩, ?_⟩
  · intro u hu v hv eq
    obtain ⟨i,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    contradiction
  · intro u hu v hv eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    rcases List.mem_append.mp hv with hw|hw
    · obtain ⟨i,_,hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      contradiction
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      contradiction

def isTerminal : Node n t m → Bool
  | .sink _ => true
  | .leaf _ _ | .edge _ => false

/-- The indicated partition orients every arc from the source side to the terminal side. -/
theorem bipartite (a b : Fin m → Fin n) {u v : Node n t m} (h : Arc a b u v) :
    isTerminal u = false ∧ isTerminal v = true := by
  cases u <;> cases v <;> simp_all [Arc,successors,isTerminal]

theorem no_two_step (a b : Fin m → Fin n) {u v w : Node n t m} (hu : Arc a b u v) :
    ¬ Arc a b v w := by
  intro hv
  have pu := (bipartite a b hu).2
  have pv := (bipartite a b hv).1
  rw [pu] at pv
  contradiction

theorem transitive (a b : Fin m → Fin n) {u v w : Node n t m} (hu : Arc a b u v)
    (hv : Arc a b v w) : Arc a b u w := False.elim (no_two_step a b hu hv)

theorem loopless (a b : Fin m → Fin n) (u : Node n t m) : ¬ Arc a b u u := by
  intro h
  exact no_two_step a b h h

theorem valid_iff (a b : Fin m → Fin n) (p : Node n t m → Nat) :
    Valid a b p ↔ (∀ {u v}, p u = p v → u = v) ∧
      (∀ u v, Arc a b u v → p u < p v) := by
  constructor
  · intro hp
    refine ⟨hp.inj,?_⟩
    intro u v h
    cases u with
    | sink i => simp [Arc,successors] at h
    | leaf i k =>
      obtain rfl : v = .sink i := by simpa [Arc,successors] using h
      exact hp.leaf_lt i k
    | edge e =>
      have hh : v = .sink (a e) ∨ v = .sink (b e) := by simpa [Arc,successors] using h
      rcases hh with rfl|rfl
      · exact hp.edge_lo e
      · exact hp.edge_hi e
  · rintro ⟨inj,respects⟩
    exact ⟨inj,fun i k => respects _ _ (by simp [Arc,successors]),
      fun e => respects _ _ (by simp [Arc,successors]),
      fun e => respects _ _ (by simp [Arc,successors])⟩

theorem arc_mem (a b : Fin m → Fin n) (u v : Node n t m) :
    (u,v) ∈ arcs a b t ↔ Arc a b u v := by
  simp [arcs,List.mem_flatMap,Arc,vertex_mem]

theorem arcs_nodup (a b : Fin m → Fin n) (t : Nat) (h : ∀ e, a e ≠ b e) :
    (arcs a b t).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    apply map_nd _ _ _ (by simp)
    cases u <;> simp [successors,h]
  · apply (vertices_nodup n t m).imp
    intro u v hu x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp [hu]

private def S (l : List α) (f : α → Nat) := (l.map f).sum
private theorem S_map (l : List α) (g : α → β) (f : β → Nat) :
    S (l.map g) f = S l (fun x => f (g x)) := by simp [S,List.map_map,Function.comp_def]
private theorem S_app (l r : List α) (f : α → Nat) : S (l++r) f = S l f + S r f := by simp [S]
private theorem S_flat (l : List α) (g : α → List β) (f : β → Nat) :
    S (l.flatMap g) f = S l (fun x => S (g x) f) := by
  induction l <;> simp_all [List.flatMap_cons,S]
private theorem S_const (l : List α) (c : Nat) : S l (fun _ => c) = l.length*c := by
  induction l <;> simp_all [S,Nat.succ_mul] <;> omega

private theorem sum_vertices (f : Node n t m → Nat) :
    S (vertices n t m) f =
    (sumF fun i => f (.sink i)) + (sumF fun i => sumF fun k => f (.leaf i k)) +
      (sumF fun e => f (.edge e)) := by
  simp only [vertices,terminals,privateNodes,privateRow,edgeNodes,S_app,S_flat,S_map,Nat.add_assoc]
  rfl

private theorem sum_arcs (a b : Fin m → Fin n) (f : Node n t m × Node n t m → Nat) :
    S (arcs a b t) f =
    (sumF fun i => sumF fun k => f (.leaf i k,.sink i)) +
      (sumF fun e => f (.edge e,.sink (a e)) + f (.edge e,.sink (b e))) := by
  rw [arcs,S_flat,sum_vertices]
  simp only [S_map,successors]
  simp [S,sumF,List.map_const']

private theorem ones (l : List α) : S l (fun _ => 1) = l.length := by simp [S_const]

theorem vertex_count (n t m : Nat) : (vertices n t m).length = n + n*t + m := by
  rw [← ones,sum_vertices]
  simp [sumF,List.map_const',List.sum_replicate_nat]

theorem arc_count (a b : Fin m → Fin n) (t : Nat) : (arcs a b t).length = n*t+2*m := by
  rw [← ones,sum_arcs]
  simp [sumF,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

/-- The cost implementation sums the actual arc lengths, including both endpoint arcs. -/
theorem cost_eq (a b : Fin m → Fin n) (p : Node n t m → Nat) :
    ((arcs a b t).map fun e => p e.2 - p e.1).sum = rawCost a b p :=
  sum_arcs a b (fun e => p e.2-p e.1)

theorem published_counts (a b : Fin m → Fin n) :
    (vertices n (n^4) m).length = n^5+n+m ∧ (arcs a b (n^4)).length = n^5+2*m := by
  have h : n*(n^4) = n^5 := by rw [Nat.pow_succ n 4, Nat.mul_comm]
  exact ⟨by rw [vertex_count,h,Nat.add_comm n (n^5)], by rw [arc_count,h]⟩

end Audit2012.Gadget
