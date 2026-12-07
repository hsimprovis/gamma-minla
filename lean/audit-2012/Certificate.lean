import Orders

namespace Audit2012.Certificate

abbrev Arc (n : Nat) := Fin n × Fin n

/-- The two arrays carry data only. The checker verifies that they are mutual inverses. -/
structure Tables (n : Nat) where
  rank : Vector (Fin n) n
  vertex : Vector (Fin n) n

def forward (r : Fin n → Fin n) (arcs : List (Arc n)) : Prop :=
  ∀ a ∈ arcs, r a.1 < r a.2

def length (r : Fin n → Fin n) (arcs : List (Arc n)) : Nat :=
  (arcs.map fun a => (r a.2).val - (r a.1).val).sum

def inverse (c : Tables n) : Prop :=
  ∀ i, c.vertex.get (c.rank.get i) = i ∧ c.rank.get (c.vertex.get i) = i

def check (arcs : List (Arc n)) (bound : Int) (c : Tables n) : Bool :=
  (List.finRange n).all (fun i =>
    c.vertex.get (c.rank.get i) == i && c.rank.get (c.vertex.get i) == i) &&
  arcs.all (fun a => decide (c.rank.get a.1 < c.rank.get a.2)) &&
  decide ((length c.rank.get arcs : Int) ≤ bound)

@[simp] private theorem mem_finRange (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem check_iff (arcs : List (Arc n)) (bound : Int) (c : Tables n) :
    check arcs bound c = true ↔
    inverse c ∧ forward c.rank.get arcs ∧ (length c.rank.get arcs : Int) ≤ bound := by
  simp [check,inverse,forward,List.all_eq_true,and_assoc]

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

/-- A certificate is accepted exactly when some permutation of all n vertices
    places every arc forward and has total arc length within the integer bound. -/
theorem certificate_correct (arcs : List (Arc n)) (bound : Int) :
    (∃ c : Tables n, check arcs bound c = true) ↔
    ∃ o : Order n, forward o.rank arcs ∧ (length o.rank arcs : Int) ≤ bound := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨inv,fw,cost⟩ := (check_iff arcs bound c).mp h
    let o : Order n := ⟨c.rank.get,c.vertex.get,fun i => (inv i).1,fun i => (inv i).2⟩
    exact ⟨o,fw,cost⟩
  · rintro ⟨o,fw,cost⟩
    let c : Tables n := ⟨Vector.ofFn o.rank,Vector.ofFn o.vertex⟩
    have r : c.rank.get = o.rank := funext (get_ofFn o.rank)
    have v : c.vertex.get = o.vertex := funext (get_ofFn o.vertex)
    refine ⟨c,(check_iff arcs bound c).mpr ?_⟩
    simp only [inverse,r,v]
    exact ⟨fun i => ⟨o.vr i,o.rv i⟩,fw,cost⟩

end Audit2012.Certificate
