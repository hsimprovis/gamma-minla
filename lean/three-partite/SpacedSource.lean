import SmallData

/-! Subdivide every input edge twice and space the new vertices in two
separate bands. The unused indices are isolated. -/
namespace Gamma.Reduction.Spaced

variable {n : Nat}

private theorem card_le [DecidableEq α] {l r : List α} (hd : l.Nodup)
    (hs : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    have ar : a ∈ r := hs (by simp)
    have sub : l ⊆ r.erase a := by
      intro b hb
      have ne : b ≠ a := by intro e; subst b; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs (by simp [hb]))
    have length := ih ht sub
    rw [List.length_erase_of_mem ar] at length
    have := List.length_pos_of_mem ar
    simp only [List.length_cons]
    omega

private theorem unique_pairs (g : Graph n) : (pairs g).Nodup := by
  let row := fun u : Fin n =>
    ((List.finRange n).filter (fun v => u.val < v.val && g u v)).map fun v => (u.val,v.val)
  have allRows (l : List (Fin n)) (hd : l.Nodup) : (l.flatMap row).Nodup := by
    induction l with
    | nil => simp
    | cons u l ih =>
      obtain ⟨hu,ht⟩ := List.nodup_cons.mp hd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_,ih ht,?_⟩
      · apply List.pairwise_map.mpr
        exact ((nodup_vertices n).filter _).imp
          (fun h e => h (Fin.ext (congrArg Prod.snd e)))
      · intro a ha b hb eq
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp hb
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
        have e : u = w := Fin.ext (congrArg Prod.fst eq)
        exact hu (e.symm ▸ hw)
  exact allRows _ (nodup_vertices n)

private theorem split_length (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun a => !(p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e] <;> omega

private def cover (E : Edges) (c : List Nat) : Prop :=
  ∀ p ∈ E, p.1 ∈ c ∨ p.2 ∈ c

/-- Repeated vertices in a list representing a cover are harmless. -/
private theorem complement (g : Graph n) (k : Nat) :
    independentYes g k ↔ ∃ c : List Nat, c.length + k ≤ n ∧ cover (pairs g) c := by
  constructor
  · rintro ⟨l,hd,hk,hi⟩
    let p := fun a : Fin n => decide (a ∈ l)
    let c := ((List.finRange n).filter fun a => !(p a)).map Fin.val
    have mem (a : Fin n) (h : a ∉ l) : a.val ∈ c :=
      List.mem_map.mpr ⟨a,by simp [p,mem_vertices,h],rfl⟩
    refine ⟨c,?_,?_⟩
    · have le : l.length ≤ ((List.finRange n).filter p).length :=
        card_le hd (by intro a ha; simp [p,mem_vertices,ha])
      have len := split_length (List.finRange n) p
      rw [List.length_finRange] at len
      unfold c
      rw [List.length_map]
      omega
    · intro e he
      rw [← weighted_pairs] at he
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      obtain ⟨lt,edge,_⟩ := (weighted_spec g f).mp hf
      by_cases hu : f.u ∈ l
      · right
        apply mem
        intro hv
        have := hi f.u hu f.v hv lt
        simp [edge] at this
      · exact Or.inl (mem _ hu)
  · rintro ⟨c,hk,hc⟩
    let p := fun a : Fin n => decide (a.val ∈ c)
    let l := (List.finRange n).filter fun a => !(p a)
    refine ⟨l,(nodup_vertices n).filter _,?_,?_⟩
    · have sub : ((List.finRange n).filter p).map Fin.val ⊆ c := by
        intro x hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        exact of_decide_eq_true (List.mem_filter.mp ha).2
      have hd : (((List.finRange n).filter p).map Fin.val).Nodup :=
        List.pairwise_map.mpr (((nodup_vertices n).filter p).imp (fun h e => h (Fin.ext e)))
      have le := card_le hd sub
      rw [List.length_map] at le
      have len := split_length (List.finRange n) p
      rw [List.length_finRange] at len
      unfold l
      omega
    · intro u hu v hv lt
      apply Bool.eq_false_iff.mpr
      intro edge
      have hm : (u.val,v.val) ∈ pairs g := by
        rw [← weighted_pairs]
        exact List.mem_map.mpr ⟨⟨u,v,v.val-u.val⟩,
          (weighted_spec _ _).mpr ⟨lt,edge,rfl⟩,rfl⟩
      have bad := hc _ hm
      simp [l,p] at hu hv
      exact bad.elim hu hv

def s (g : Graph n) := n + (pairs g).length
def N (g : Graph n) := 5*s g
def target (g : Graph n) (k : Nat) := k + 4*s g

theorem positive (g : Graph n) (h : 0<n) : 0<N g := by unfold N s; omega

theorem target_le (g : Graph n) {k : Nat} (h : k≤n) : target g k ≤ N g := by
  unfold target N s
  omega

theorem linear (g : Graph n) (h : (pairs g).length ≤ 2*n) : N g ≤ 15*n := by
  unfold N s
  omega

abbrev Index (g : Graph n) := Fin (pairs g).length
def x (g : Graph n) (e : Index g) := 2*s g + e.val
def y (g : Graph n) (e : Index g) := 4*s g + e.val
def u (g : Graph n) (e : Index g) := ((pairs g).get e).1
def v (g : Graph n) (e : Index g) := ((pairs g).get e).2

def path (g : Graph n) (e : Index g) : Edges :=
  [(u g e,x g e),(x g e,y g e),(v g e,y g e)]
def paths (g : Graph n) := (List.finRange (pairs g).length).flatMap (path g)
def graph (g : Graph n) : Graph (N g) :=
  fun a b => decide ((a.val,b.val) ∈ paths g)

private theorem endpoints (g : Graph n) (e : Index g) : u g e < v g e ∧ v g e < n := by
  have he : (u g e,v g e) ∈ pairs g := (pairs g).get_mem e
  rw [← weighted_pairs] at he
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp he
  have lt := ((weighted_spec g f).mp hf).1
  have eqs := Prod.mk.inj eq
  exact ⟨by omega,by have := f.v.isLt; omega⟩

theorem bounds (g : Graph n) (p : Nat × Nat) (hp : p ∈ paths g) :
    p.1 < p.2 ∧ p.2 < N g ∧ Small.unit (N g) ≤ p.2 - p.1 := by
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hp
  obtain ⟨lt,hi⟩ := endpoints g e
  have idx := e.isLt
  simp only [path,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;>
    simp only [N,x,y,s,Small.unit] <;> omega

theorem mem_paths (g : Graph n) (p : Nat × Nat) :
    p ∈ pairs (graph g) ↔ p ∈ paths g := by
  constructor
  · intro hp
    rw [← weighted_pairs] at hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    exact of_decide_eq_true ((weighted_spec _ _).mp hf).2.1
  · intro hp
    obtain ⟨lt,hi,_⟩ := bounds g p hp
    let a : Fin (N g) := ⟨p.1,by omega⟩
    let b : Fin (N g) := ⟨p.2,hi⟩
    rw [← weighted_pairs]
    exact List.mem_map.mpr ⟨⟨a,b,b.val-a.val⟩,
      (weighted_spec _ _).mpr ⟨lt,decide_eq_true hp,rfl⟩,rfl⟩

theorem separated (g : Graph n) : ∀ i j, (i,j) ∈ pairs (graph g) → Small.unit (N g) ≤ j-i :=
  fun i j h => (bounds g _ ((mem_paths g (i,j)).mp h)).2.2

theorem sparse (g : Graph n) : (pairs (graph g)).length ≤ N g := by
  have len (l : List (Index g)) : (l.flatMap (path g)).length = 3*l.length := by
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
                     change 3 + _ = _
                     omega
  have le := card_le (unique_pairs (graph g)) (r:=paths g) (fun {_} h => (mem_paths g _).mp h)
  unfold paths at le
  rw [len,List.length_finRange] at le
  unfold N s
  omega

private theorem cover_old (g : Graph n) (c : List Nat) :
    cover (pairs g) c ↔ ∀ e : Index g, u g e ∈ c ∨ v g e ∈ c := by
  constructor
  · exact fun h e => h _ ((pairs g).get_mem e)
  · intro h p hp
    obtain ⟨e,rfl⟩ := List.mem_iff_get.mp hp
    exact h e

private def coversPath (g : Graph n) (c : List Nat) (e : Index g) : Prop :=
  (u g e ∈ c ∨ x g e ∈ c) ∧ (x g e ∈ c ∨ y g e ∈ c) ∧ (v g e ∈ c ∨ y g e ∈ c)

private theorem cover_new (g : Graph n) (c : List Nat) :
    cover (pairs (graph g)) c ↔ ∀ e : Index g, coversPath g c e := by
  constructor
  · intro h e
    have inc (p : Nat × Nat) (hp : p ∈ path g e) : p ∈ pairs (graph g) :=
      (mem_paths g p).mpr (List.mem_flatMap.mpr ⟨e,mem_vertices e,hp⟩)
    exact ⟨h _ (inc (u g e,x g e) (by simp [path])),
      h _ (inc (x g e,y g e) (by simp [path])),
      h _ (inc (v g e,y g e) (by simp [path]))⟩
  · intro h p hp
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp ((mem_paths g p).mp hp)
    simp only [path,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact (h e).1
    · exact (h e).2.1
    · exact (h e).2.2

private theorem extend_cover (g : Graph n) (c : List Nat) (h : cover (pairs g) c) :
    ∃ d, cover (pairs (graph g)) d ∧ d.length = c.length + (pairs g).length := by
  let add := fun e : Index g => if u g e ∈ c then y g e else x g e
  let d := c ++ (List.finRange (pairs g).length).map add
  refine ⟨d,(cover_new g d).mpr ?_,by simp [d]⟩
  intro e
  have new : add e ∈ d := List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,mem_vertices e,rfl⟩))
  have old {i} (hi : i ∈ c) : i ∈ d := List.mem_append.mpr (.inl hi)
  by_cases hu : u g e ∈ c
  · rw [show add e = y g e by simp [add,hu]] at new
    exact ⟨.inl (old hu),.inr new,.inr new⟩
  · rw [show add e = x g e by simp [add,hu]] at new
    have hv := ((cover_old g c).mp h e).resolve_left hu
    exact ⟨.inr new,.inl new,.inl (old hv)⟩

/-- Remove the two internal vertices. If both were paid for, we may put
the first endpoint in the cover, and still save one vertex. -/
private theorem shorten (a b i j : Nat) (c : List Nat) (ne : a ≠ b) (ja : j ≠ a) (ib : i ≠ b)
    (h : (i ∈ c ∨ a ∈ c) ∧ (a ∈ c ∨ b ∈ c) ∧ (j ∈ c ∨ b ∈ c)) :
    ∃ d : List Nat, d.length + 1 ≤ c.length ∧ (i ∈ d ∨ j ∈ d) ∧
      ∀ t, t ≠ a → t ≠ b → t ∈ c → t ∈ d := by
  by_cases ha : a ∈ c
  · have len := List.length_pos_of_mem ha
    by_cases hb : b ∈ c
    · have hb' := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
      have lb := List.length_pos_of_mem hb'
      refine ⟨i :: (c.erase a).erase b,?_,.inl (by simp),?_⟩
      · rw [List.length_cons,List.length_erase_of_mem hb',List.length_erase_of_mem ha]
        rw [List.length_erase_of_mem ha] at lb
        omega
      · intro t ta tb ht
        exact List.mem_cons.mpr (.inr ((List.mem_erase_of_ne tb).mpr
          ((List.mem_erase_of_ne ta).mpr ht)))
    · have hj := h.2.2.resolve_right hb
      refine ⟨c.erase a,?_,.inr ((List.mem_erase_of_ne ja).mpr hj),
        fun t ta _ => (List.mem_erase_of_ne ta).mpr⟩
      rw [List.length_erase_of_mem ha]; omega
  · have hb := h.2.1.resolve_left ha
    have len := List.length_pos_of_mem hb
    have hi := h.1.resolve_right ha
    refine ⟨c.erase b,?_,.inl ((List.mem_erase_of_ne ib).mpr hi),
      fun t _ tb => (List.mem_erase_of_ne tb).mpr⟩
    rw [List.length_erase_of_mem hb]; omega

private theorem compress (g : Graph n) (l : List (Index g)) (hd : l.Nodup)
    (c : List Nat) (hc : ∀ e ∈ l, coversPath g c e) :
    ∃ d : List Nat, d.length + l.length ≤ c.length ∧
      (∀ i, i < n → i ∈ c → i ∈ d) ∧ (∀ e ∈ l, u g e ∈ d ∨ v g e ∈ d) := by
  induction l generalizing c with
  | nil => exact ⟨c,by simp,fun _ _ h => h,by simp⟩
  | cons e l ih =>
    obtain ⟨he,ht⟩ := List.nodup_cons.mp hd
    obtain ⟨lt,hi⟩ := endpoints g e
    have idx := e.isLt
    obtain ⟨a,len,paid,keep⟩ := shorten (x g e) (y g e) (u g e) (v g e) c
      (by unfold x y s; omega) (by unfold x s; omega) (by unfold y s; omega)
      (hc e (by simp))
    have old (i : Nat) (h : i < n) : i ∈ c → i ∈ a :=
      keep i (by unfold x s; omega) (by unfold y s; omega)
    have rest (f : Index g) (hf : f ∈ l) : coversPath g a f := by
      have idx' := f.isLt
      have ne : f.val ≠ e.val := by intro eq; exact he ((Fin.ext eq : f = e) ▸ hf)
      have kx := keep (x g f) (by unfold x; omega) (by unfold x y s; omega)
      have ky := keep (y g f) (by unfold x y s; omega) (by unfold y; omega)
      obtain ⟨fu,fv⟩ := endpoints g f
      obtain ⟨one,two,three⟩ := hc f (by simp [hf])
      exact ⟨one.imp (old _ (Nat.lt_trans fu fv)) kx,two.imp kx ky,three.imp (old _ fv) ky⟩
    obtain ⟨d,bound,stay,covered⟩ := ih ht a rest
    refine ⟨d,by rw [List.length_cons]; omega,fun i h hi => stay i h (old i h hi),?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact paid.imp (stay _ (Nat.lt_trans lt hi)) (stay _ hi)
    · exact covered f hf

/-- The isolated vertices are accounted for by taking complements. -/
theorem correct (g : Graph n) (k : Nat) :
    independentYes g k ↔ independentYes (graph g) (target g k) := by
  rw [complement,complement]
  constructor
  · rintro ⟨c,hk,hc⟩
    obtain ⟨d,hd,len⟩ := extend_cover g c hc
    refine ⟨d,?_,hd⟩
    unfold target N s
    omega
  · rintro ⟨c,hk,hc⟩
    obtain ⟨d,len,_,hd⟩ := compress g _ (nodup_vertices (pairs g).length) c
      (fun e _ => (cover_new g c).mp hc e)
    refine ⟨d,?_,(cover_old g d).mpr (fun e => hd e (mem_vertices e))⟩
    rw [List.length_finRange] at len
    unfold target N s at hk
    omega

#print axioms correct
#print axioms sparse
#print axioms separated
#print axioms linear

end Gamma.Reduction.Spaced
