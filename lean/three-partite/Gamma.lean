import Std

/-!
# Directed minimum linear arrangement

A graph is its full adjacency matrix. An arrangement lists vertex IDs from
left to right. Zero-based positions give the same arc lengths as one-based
positions. All arcs count in the objective, including transitive arcs.
-/

namespace Gamma

abbrev Graph (n : Nat) := Fin n → Fin n → Bool
abbrev Order (n : Nat) := List (Fin n)

variable {n : Nat}

@[simp] theorem mem_vertices (v : Fin n) : v ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨v, rfl⟩

theorem nodup_vertices (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt he
  have hv := congrArg Fin.val he
  simp only [List.getElem_finRange, Fin.cast] at hv
  omega

instance finiteAll (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∀ v, P v) :=
  decidable_of_iff (∀ v ∈ List.finRange n, P v)
    ⟨fun h v => h v (mem_vertices v), fun h v _ => h v⟩

instance finiteExists (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ v, P v) :=
  decidable_of_iff (∃ v ∈ List.finRange n, P v)
    ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, mem_vertices v, h⟩⟩

abbrev Arc (g : Graph n) (u v : Fin n) : Prop := g u v = true
abbrev SubsetOut (g : Graph n) (u v : Fin n) : Prop :=
  ∀ x, Arc g u x → Arc g v x

/-- Looplessness and nesting of successor sets. -/
abbrev IsGamma (g : Graph n) : Prop :=
  (∀ u, ¬ Arc g u u) ∧ (∀ u v, SubsetOut g u v ∨ SubsetOut g v u)

/-- For a Γ-oriented graph, every directed path has at most three vertices. -/
abbrev HeightLE3 (g : Graph n) : Prop :=
  ∀ u v x y, Arc g u v → Arc g v x → ¬ Arc g x y

theorem arc_subset {g : Graph n} (hg : IsGamma g) {u v : Fin n}
    (huv : Arc g u v) : SubsetOut g v u := by
  rcases hg.2 v u with h | h
  · exact h
  · exact False.elim (hg.1 v (h v huv))

theorem transitive {g : Graph n} (hg : IsGamma g) {u v w : Fin n}
    (huv : Arc g u v) (hvw : Arc g v w) : Arc g u w :=
  arc_subset hg huv w hvw

theorem asymmetric {g : Graph n} (hg : IsGamma g) {u v : Fin n}
    (huv : Arc g u v) : ¬ Arc g v u :=
  fun hvu => hg.1 u (transitive hg huv hvu)

abbrev Source (g : Graph n) (v : Fin n) : Prop := ∀ u, ¬ Arc g u v
abbrev Sink (g : Graph n) (v : Fin n) : Prop := ∀ u, ¬ Arc g v u
abbrev Middle (g : Graph n) (v : Fin n) : Prop :=
  (∃ u, Arc g u v) ∧ (∃ w, Arc g v w)

theorem height_iff_no_middle_arc (g : Graph n) :
    HeightLE3 g ↔ ∀ u v, Middle g u → Middle g v → ¬ Arc g u v := by
  constructor
  · intro h u v hu hv huv
    obtain ⟨x, hx⟩ := hu.1
    obtain ⟨y, hy⟩ := hv.2
    exact h x u v y hx huv hy
  · intro h u v x y huv hvx hxy
    exact h v x ⟨⟨u, huv⟩, ⟨x, hvx⟩⟩ ⟨⟨v, hvx⟩, ⟨y, hxy⟩⟩ hvx

def pos (p : Order n) (v : Fin n) : Nat := p.idxOf v

abbrev Feasible (g : Graph n) (p : Order n) : Prop :=
  p.Perm (List.finRange n) ∧ ∀ u v, Arc g u v → pos p u < pos p v

def arcs (g : Graph n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter (g u)).map (fun v => (u, v))

def cost (g : Graph n) (p : Order n) : Nat :=
  ((arcs g).map fun e => pos p e.2 - pos p e.1).sum

def Optimal (g : Graph n) (p : Order n) : Prop :=
  Feasible g p ∧ ∀ q, Feasible g q → cost g p ≤ cost g q

def outdegree (g : Graph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (g v)).length

def indegree (g : Graph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => g u v)).length

def weight (g : Graph n) (v : Fin n) : Int :=
  (indegree g v : Int) - (outdegree g v : Int)

/-- Two distinct sources, both feeding middles. Every sink has a middle
predecessor. Source a has the larger (possibly equal) successor set. -/
abbrev TwoSource (g : Graph n) (a b : Fin n) : Prop :=
  IsGamma g ∧ HeightLE3 g ∧ a ≠ b ∧
  (∀ x, Source g x ↔ x = a ∨ x = b) ∧
  SubsetOut g b a ∧
  (∃ m, Middle g m ∧ Arc g a m) ∧
  (∃ m, Middle g m ∧ Arc g b m) ∧
  (∀ t, Sink g t → ∃ m, Middle g m ∧ Arc g m t)

abbrev Eligible (g : Graph n) (a m : Fin n) : Prop :=
  Middle g m ∧ ∀ u, Arc g u m ↔ u = a

/-- Either orientation of the two sources is allowed. -/
abbrev Between (p : Order n) (a b m : Fin n) : Prop :=
  (pos p a < pos p m ∧ pos p m < pos p b) ∨
  (pos p b < pos p m ∧ pos p m < pos p a)

/-- An end of the successor-count ordering. Ties can be ordered freely.
The empty choice and the full choice satisfy both inequalities. -/
abbrev EndChoice (g : Graph n) (a b : Fin n) (p : Order n) : Prop :=
  (∀ x, Between p a b x → Eligible g a x) ∧
  ((∀ x y, Between p a b x → Eligible g a y → ¬ Between p a b y →
    outdegree g x ≤ outdegree g y) ∨
   (∀ x y, Between p a b x → Eligible g a y → ¬ Between p a b y →
    outdegree g y ≤ outdegree g x))

def TwoSourceConjecture : Prop :=
  ∀ (n : Nat) (g : Graph n) (a b : Fin n),
    TwoSource g a b → ∃ p, Optimal g p ∧ EndChoice g a b p

theorem both_precede_sinks {g : Graph n} {a b t : Fin n}
    (h : TwoSource g a b) (ht : Sink g t) : Arc g a t ∧ Arc g b t := by
  rcases h with ⟨hg, hh, _, _, hsub, _, ⟨x, hx, hbx⟩, hs⟩
  obtain ⟨m, hm, hmt⟩ := hs t ht
  have hbt : Arc g b t := by
    rcases hg.2 m b with h | h
    · exact h t hmt
    · exact False.elim ((height_iff_no_middle_arc g).mp hh m x hm hx (h x hbx))
  exact ⟨hsub t hbt, hbt⟩

theorem between_eligible {g : Graph n} {a b x : Fin n} {p : Order n}
    (h : TwoSource g a b) (hp : Feasible g p) (hx : Between p a b x) :
    Eligible g a x ∧ pos p a < pos p b := by
  have hs := h.2.2.2.1
  have hx' : x ≠ a ∧ x ≠ b := by
    constructor <;> intro heq <;> subst x <;> unfold Between at hx <;> omega
  have pred : ∃ u, Arc g u x := by
    apply Classical.byContradiction
    intro hn
    rcases (hs x).mp (fun u hu => hn ⟨u, hu⟩) with he | he
    · exact hx'.1 he
    · exact hx'.2 he
  have succ : ∃ u, Arc g x u := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨hat, hbt⟩ := both_precede_sinks h (fun u hu => hn ⟨u, hu⟩)
    have ha := hp.2 _ _ hat
    have hb := hp.2 _ _ hbt
    unfold Between at hx
    omega
  have onlyA : ∀ u, Arc g u x → u = a := by
    intro u hu
    have huSource : Source g u := by
      intro v hv
      obtain ⟨t, ht⟩ := succ
      exact h.2.1 v u x t hv hu ht
    rcases (hs u).mp huSource with he | he
    · exact he
    · subst u
      have ha := hp.2 _ _ (h.2.2.2.2.1 x hu)
      have hb := hp.2 _ _ hu
      unfold Between at hx
      omega
  have ha : Arc g a x := by
    obtain ⟨u, hu⟩ := pred
    rw [onlyA u hu] at hu
    exact hu
  refine ⟨⟨⟨pred, succ⟩, fun u => ⟨onlyA u, fun h => h ▸ ha⟩⟩, ?_⟩
  have hax := hp.2 _ _ ha
  unfold Between at hx
  omega

/-! ## Bit masks of prefixes -/

def step (m : Nat) (v : Fin n) : Nat := m ||| (1 <<< v.val)

def mask (p : Order n) : Nat := p.foldl step 0

def full (n : Nat) : Nat := mask (List.finRange n)

def predMask (g : Graph n) (v : Fin n) : Nat :=
  mask ((List.finRange n).filter (fun u => g u v))

def legal (g : Graph n) (m : Nat) (v : Fin n) : Bool :=
  !m.testBit v.val && ((m &&& predMask g v) == predMask g v)

def eligibleList (g : Graph n) (a : Fin n) : Order n :=
  (List.finRange n).filter (fun x => Eligible g a x)

def orderedSplit (xs : Order n) (r : Fin n → Fin n → Bool) (m : Nat) : Bool :=
  xs.all fun x => !m.testBit x.val || xs.all fun y => m.testBit y.val || r x y

def allowed (g : Graph n) (a b : Fin n) (m : Nat) (v : Fin n) : Bool :=
  legal g m v && (v != b ||
    orderedSplit (eligibleList g a) (fun x y => outdegree g x ≤ outdegree g y) m ||
    orderedSplit (eligibleList g a) (fun x y => outdegree g y ≤ outdegree g x) m)

def validFrom (ok : Nat → Fin n → Bool) (m : Nat) : Order n → Prop
  | [] => m = full n
  | v :: q => ok m v = true ∧ validFrom ok (step m v) q

def crosses (m : Nat) (e : Fin n × Fin n) : Nat :=
  if m.testBit e.1.val && !m.testBit e.2.val then 1 else 0

def cut (g : Graph n) (m : Nat) : Nat := ((arcs g).map (crosses m)).sum

def costFrom (g : Graph n) (m : Nat) : Order n → Nat
  | [] => 0
  | v :: q => cut g m + costFrom g (step m v) q

/-! ## Reference solver -/

/-- Enumerate every list without repetitions of length k. -/
def arrangements (n : Nat) : Nat → List (Order n)
  | 0 => [[]]
  | k+1 => (arrangements n k).flatMap fun p =>
    ((List.finRange n).filter (fun v => v ∉ p)).map (fun v => v :: p)

theorem arrangements_complete (p : Order n) (h : p.Nodup) :
    p ∈ arrangements n p.length := by
  induction p with
  | nil => simp [arrangements]
  | cons v p ih =>
    obtain ⟨hv, hp⟩ := List.nodup_cons.mp h
    simp only [List.length_cons, arrangements, List.mem_flatMap]
    refine ⟨p, ih hp, ?_⟩
    exact List.mem_map.mpr ⟨v, by simp [hv], rfl⟩

def candidates (g : Graph n) : List (Order n) :=
  (arrangements n n).filter (fun p => Feasible g p)

theorem mem_candidates (g : Graph n) (p : Order n) :
    p ∈ candidates g ↔ Feasible g p := by
  simp only [candidates, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    have hl : p.length = n := by simpa using h.1.length_eq
    have hd : p.Nodup := h.1.nodup_iff.mpr (nodup_vertices n)
    exact ⟨by simpa [hl] using arrangements_complete p hd, h⟩

def best (g : Graph n) (p : Order n) : List (Order n) → Order n
  | [] => p
  | q :: qs =>
    let r := best g q qs
    if cost g p ≤ cost g r then p else r

theorem best_spec (g : Graph n) (p : Order n) (ps : List (Order n)) :
    best g p ps ∈ p :: ps ∧
    ∀ q ∈ p :: ps, cost g (best g p ps) ≤ cost g q := by
  induction ps generalizing p with
  | nil => simp [best]
  | cons r rs ih =>
    obtain ⟨hm, hc⟩ := ih r
    simp only [best]
    split
    · rename_i h
      refine ⟨by simp, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact Nat.le_trans h (hc _ hq)
    · rename_i h
      refine ⟨List.mem_cons.mpr (.inr hm), ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · exact hc _ hq

/-- A factorial-time reference solver. -/
def exhaustive (g : Graph n) : Option (Order n) :=
  match candidates g with
  | [] => none
  | p :: ps => some (best g p ps)

theorem exhaustive_correct (g : Graph n) :
    match exhaustive g with
    | none => ∀ q, ¬ Feasible g q
    | some p => Optimal g p := by
  unfold exhaustive
  cases h : candidates g with
  | nil =>
    intro q hq
    have hm := (mem_candidates g q).mpr hq
    simp [h] at hm
  | cons p ps =>
    obtain ⟨hm, hc⟩ := best_spec g p ps
    refine ⟨(mem_candidates g _).mp (h.symm ▸ hm), ?_⟩
    intro q hq
    exact hc q (h ▸ (mem_candidates g q).mpr hq)

end Gamma
