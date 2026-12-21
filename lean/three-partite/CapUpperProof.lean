import CapCross
import CapUpper

/-! The two-page layout yields one almost proper coloring per residue.
The phase at a short job is a finite search through the incident ports.
Truncating either end of a component does not change the argument. -/
namespace Cap.Windows.Geo
open Gamma.CapEnergy
variable {m d n e R : Nat} {W : Windows m d} {N : Network n e} (G : Geo W N R)

private theorem ordered {v w : Fin n} {t s : Nat} (hs : s ≤ N.last w)
    (h : G.base v + t < G.base w + s) : v < w ∨ (v = w ∧ t < s) := by
  by_cases lt : v < w
  · exact .inl lt
  by_cases gt : w < v
  · have := G.blocks _ _ gt; omega
  have : v = w := by omega
  subst w; omega

/-- Sorting incidences keeps edges with a shared vertex from crossing. -/
theorem long_long (valid : N.Valid) (f g : Fin e)
    (h : G.crosses (.inr f) (.inr g)) : G.page f ≠ G.page g := by
  simp only [crosses, lo, hi, start, finish] at h
  have a := G.ordered (t := (N.edge f).i) (v := (N.edge f).u) (valid.left g) (by omega)
  have b := G.ordered (t := (N.edge g).i) (v := (N.edge g).u) (valid.right f) (by omega)
  have c := G.ordered (t := (N.edge f).j) (v := (N.edge f).v) (valid.right g) (by omega)
  apply G.pages
  · rcases a with lt | ⟨eq,lt⟩
    · exact lt
    have := G.starts f g eq lt; omega
  · rcases b with lt | ⟨eq,lt⟩
    · exact lt
    have := G.sides f g eq.symm; omega
  · rcases c with lt | ⟨eq,lt⟩
    · exact lt
    have := G.ends f g eq lt; omega

/-- The cut after t has residue t mod R. -/
private def component (h : Fin R) (t : Nat) := (t + (R - 1 - h.val)) / R

private theorem continuous (h : Fin R) (t : Nat) (ne : t % R ≠ h.val) :
    component h (t+1) = component h t := by
  have pos : 0 < R := by omega
  have rem := Nat.mod_lt t pos
  have div := Nat.div_add_mod t R
  let a := t % R + (R - 1 - h.val)
  have aux : (a+1)/R = a/R := by
    by_cases small : t % R < h.val
    · rw [Nat.div_eq_of_lt (show a+1 < R by unfold a; omega),
          Nat.div_eq_of_lt (show a < R by unfold a; omega)]
    · have b1 : (a+1)/R = 1 := Nat.div_eq_of_lt_le (by unfold a; omega) (by unfold a; omega)
      have b2 : a/R = 1 := Nat.div_eq_of_lt_le (by unfold a; omega) (by unfold a; omega)
      omega
  unfold component
  rw [show t+1+(R-1-h.val) = R*(t/R)+(a+1) by unfold a; omega,
      show t+(R-1-h.val) = R*(t/R)+a by unfold a; omega,
      Nat.mul_add_div pos, Nat.mul_add_div pos, aux]

private theorem close_indices (h : Fin R) (t s : Nat)
    (eq : component h t = component h s) : t < s + R ∧ s < t + R := by
  have pos : 0 < R := Nat.zero_lt_of_lt h.isLt
  unfold component at eq
  have div1 := Nat.div_add_mod (t + (R - 1 - h.val)) R
  have div2 := Nat.div_add_mod (s + (R - 1 - h.val)) R
  rw [eq] at div1
  have := Nat.mod_lt (t + (R - 1 - h.val)) pos
  have := Nat.mod_lt (s + (R - 1 - h.val)) pos
  omega

include G in
private theorem unique (h : Fin R) (v : Fin n) (t s : Nat) (f g : Fin e)
    (hf : PortAt N v t f) (hg : PortAt N v s g) (eq : component h t = component h s) :
    f = g ∧ t = s := by
  by_cases he : f = g
  · subst g
    have := G.forward f
    rcases hf with a | a <;> rcases hg with b | b <;> omega
  · have := G.spaced _ _ _ _ _ hf hg he
    have := close_indices h t s eq
    omega

private def phase (h : Fin R) (v : Fin n) (k : Nat) : Bool :=
  decide (∃ f : Fin e,
    ((N.edge f).u = v ∧ component h (N.edge f).i = k ∧
       alternator (!G.page f) (N.edge f).i = true) ∨
    ((N.edge f).v = v ∧ component h (N.edge f).j = k ∧
       alternator (!G.page f) (N.edge f).j = true))

private theorem phase_at (h : Fin R) (v : Fin n) (t : Nat) (f : Fin e)
    (hf : PortAt N v t f) :
    G.phase h v (component h t) = alternator (!G.page f) t := by
  rw [Bool.eq_iff_iff, phase, decide_eq_true_eq]
  constructor
  · rintro ⟨g, ⟨a,b,c⟩ | ⟨a,b,c⟩⟩
    · obtain ⟨rfl,rfl⟩ := G.unique h v t _ f g hf (.inl ⟨a,rfl⟩) b.symm
      exact c
    · obtain ⟨rfl,rfl⟩ := G.unique h v t _ f g hf (.inr ⟨a,rfl⟩) b.symm
      exact c
  · intro hc
    refine ⟨f,?_⟩
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl,hc⟩
    · exact .inr ⟨rfl,rfl,hc⟩

def paint (h : Fin R) : Label n e → Bool
  | .inr f => G.page f
  | .inl (v,t) => alternator (G.phase h v (component h t)) t

def color (h : Fin R) (i : Fin m) : Bool := G.paint h (G.job i)

/-- On the third extension, put the earlier short of a deleted contact late. -/
def repair (i : Fin m) : Bool :=
  match G.job i with
  | .inr _ => false
  | .inl (_,t) => decide (t % R = 0)

private theorem port_opposite (h : Fin R) (v : Fin n) (t : Nat) (f : Fin e)
    (hf : PortAt N v t f) : G.paint h (.inl (v,t)) ≠ G.page f := by
  rw [paint, G.phase_at h v t f hf]
  unfold alternator
  split <;> simp

private theorem adjacent (h : Fin R) (v : Fin n) (t : Nat) (ne : t % R ≠ h.val) :
    G.paint h (.inl (v,t)) ≠ G.paint h (.inl (v,t+1)) := by
  simp only [paint, continuous h t ne, alternator]
  split <;> split <;> first | omega | simp

private theorem exception (valid : N.Valid) (i j : Fin m) (hij : W.cross i j)
    (h : Fin R) (he : G.color h i = G.color h j) :
    ∃ v t, G.job i = .inl (v,t) ∧ G.job j = .inl (v,t+1) ∧ t % R = h.val := by
  rw [G.cross_iff] at hij
  unfold color at he
  cases hi : G.job i with
  | inl p =>
    obtain ⟨v,t⟩ := p
    have ht := (G.short _ _ _ hi).1
    cases hj : G.job j with
    | inl q =>
      obtain ⟨w,s⟩ := q
      rw [hi,hj] at hij he
      obtain ⟨rfl,rfl⟩ := (G.short_short ht (G.short _ _ _ hj).1).mp hij
      refine ⟨v,t,rfl,rfl,?_⟩
      exact Classical.byContradiction fun ne => G.adjacent h v t ne he
    | inr f =>
      rw [hi,hj] at hij he
      obtain ⟨rfl,rfl⟩ := (G.short_long valid ht f).mp hij
      exact (G.port_opposite h _ _ f (.inl ⟨rfl,rfl⟩) he).elim
  | inr f =>
    cases hj : G.job j with
    | inl q =>
      obtain ⟨w,s⟩ := q
      rw [hi,hj] at hij he
      obtain ⟨rfl,rfl⟩ := (G.long_short valid (G.short _ _ _ hj).1 f).mp hij
      exact (G.port_opposite h _ _ f (.inr ⟨rfl,rfl⟩) he.symm).elim
    | inr g =>
      rw [hi,hj] at hij he
      exact (G.long_long valid f g hij he).elim

theorem almost (valid : N.Valid) (hR : 3 ≤ R) : W.Almost G.color := by
  intro i j hij
  by_cases bad : ∃ h, G.color h i = G.color h j
  · obtain ⟨h,he⟩ := bad
    obtain ⟨v,t,hi,_,ht⟩ := G.exception valid i j hij h he
    refine ⟨h,fun k ne hk => ne ?_⟩
    obtain ⟨w,s,hi',_,hs⟩ := G.exception valid i j hij k hk
    rw [hi] at hi'
    cases hi'; omega
  · exact ⟨⟨0,by omega⟩,fun k _ he => bad ⟨k,he⟩⟩

theorem repaired (valid : N.Valid) (hR : 3 ≤ R) :
    W.Repair (G.color ⟨0,by omega⟩) G.repair := by
  intro i j hij he
  obtain ⟨v,t,hi,hj,ht⟩ := G.exception valid i j hij _ he
  change t % R = 0 at ht
  have hn : (t+1) % R ≠ 0 := by
    have eq := Nat.div_add_mod t R
    rw [show t+1 = R*(t/R)+1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < R)]
    decide
  simp [repair, hi, hj, ht, hn]

include G in
theorem upper (valid : N.Valid) (hR : 3 ≤ R) :
    (∃ xs : List W.Ext, xs.length = 2*R ∧ W.Fold xs (R-1)) ∧
    (∃ xs : List W.Ext, xs.length = 3 ∧ W.Fold xs 1) :=
  ⟨W.fractional_of_almost (by omega) G.color (G.almost valid hR),
   W.three_of_repair _ _ (G.repaired valid hR)⟩

end Cap.Windows.Geo
