import LayoutOrder
namespace Gamma.Reduction.Layout
open Transfer

abbrev MiddleIndex (I : Instance) := Fin (Reduction.total I.middles)
abbrev Sides (I : Instance) := MiddleIndex I → Side
abbrev Good (I : Instance) :=
  ∀ i : MiddleIndex I, pt I i = center I.A ∨ ordinary I.A (pt I i)

def stride (I : Instance) : Nat := Reduction.total I.middles + 1
def width (I : Instance) : Nat := (I.A+2)*stride I
theorem width_pos (I : Instance) : 0 < width I := Nat.mul_pos (by omega) (Nat.zero_lt_succ _)

def midBlock (I : Instance) (s : Sides I) (i : MiddleIndex I) :=
  if pt I i = center I.A then I.A+1 else gap I.A (pt I i) (s i)
def midPriority (I : Instance) (s : Sides I) (i : MiddleIndex I) :=
  if pt I i = center I.A then 0 else priority I.A (pt I i) (s i)
def midOff (I : Instance) (s : Sides I) (i : MiddleIndex I) :=
  coord (stride I) (midPriority I s i) i.val + 1

def block (I : Instance) (s : Sides I) : Tag I → Nat
  | .src i => i.val + 1
  | .snk i => 2*I.A+2-i.val
  | .mid i => midBlock I s i

def off (I : Instance) (s : Sides I) : Tag I → Nat
  | .src _ | .snk _ => 0
  | .mid i => midOff I s i

def keyTag (I : Instance) (s : Sides I) (t : Tag I) :=
  coord (width I) (block I s t) (off I s t)

def key (I : Instance) (s : Sides I) (v : Fin I.size) := keyTag I s (tag I v)

private theorem coord_inj {H a b i j : Nat} (hi : i < H) (hj : j < H)
    (he : coord H a i = coord H b j) : a = b ∧ i = j := by
  have hd : a = b := by
    rcases Nat.lt_trichotomy a b with h | h | h
    · have ha := coord_earlier (t:=j) h hi
      omega
    · exact h
    · have ha := coord_earlier (t:=i) h hj
      omega
  refine ⟨hd, ?_⟩
  subst a
  unfold coord at he
  omega

theorem midOff_lt {I : Instance} (hg : Good I) (s : Sides I) (i : MiddleIndex I) :
    midOff I s i < width I := by
  have hm : midPriority I s i ≤ I.A := by
    rcases hg i with hc | ho
    · simp [midPriority,hc]
    · unfold ordinary at ho
      unfold midPriority
      split
      · omega
      · cases s i <;> simp only [priority] <;> omega
  have hser : i.val < stride I := by have := i.isLt; unfold stride; omega
  have h := coord_earlier (t:=0) (show midPriority I s i < I.A+1 by omega) hser
  unfold coord at h
  have hh := Nat.zero_lt_succ (Reduction.total I.middles)
  change 0 < stride I at hh
  unfold midOff coord width
  rw [show I.A+2 = (I.A+1)+1 by omega, Nat.add_mul, Nat.one_mul]
  omega

theorem off_lt {I : Instance} (hg : Good I) (s : Sides I) (t : Tag I) :
    off I s t < width I := by
  cases t <;> first | exact width_pos _ | exact midOff_lt hg _ _

private theorem tagKey_inj {I : Instance} (hg : Good I) (s : Sides I) (t r : Tag I)
    (he : keyTag I s t = keyTag I s r) : t = r := by
  obtain ⟨hb,ho⟩ := coord_inj (off_lt hg s t) (off_lt hg s r) he
  cases t <;> cases r
  case src.src i j =>
    simp [block] at hb
    exact congrArg Tag.src (Fin.ext hb)
  case snk.snk i j =>
    simp only [block] at hb
    have := i.isLt
    have := j.isLt
    exact congrArg Tag.snk (Fin.ext (by omega))
  case src.snk i j =>
    simp only [block] at hb
    have := i.isLt
    have := j.isLt
    omega
  case snk.src i j =>
    simp only [block] at hb
    have := i.isLt
    have := j.isLt
    omega
  case mid.mid i j =>
    simp only [off, midOff, Nat.add_right_cancel_iff] at ho
    have hi : i.val < stride I := by have := i.isLt; unfold stride; omega
    have hj : j.val < stride I := by have := j.isLt; unfold stride; omega
    exact congrArg Tag.mid (Fin.ext (coord_inj hi hj ho).2)
  all_goals simp [off, midOff] at ho

theorem key_inj {I : Instance} (hg : Good I) (s : Sides I) {u v : Fin I.size}
    (he : key I s u = key I s v) : u = v := by
  have hh := congrArg (idOf I) (tagKey_inj hg s _ _ he)
  simpa using hh

theorem center_legal {I : Instance} (hg : Good I) (s : Sides I) (i : MiddleIndex I)
    (hc : pt I i = center I.A) :
    legalAt (grid I.A (width I) (width_pos I)) (pt I i) (key I s (mid I i)) := by
  rw [hc]
  simp only [key, tag_mid, keyTag, block, midBlock, if_pos hc, off]
  exact canonical_center (width_pos I) (midOff_lt hg s i)

theorem pt_place {I : Instance} (s : Sides I) (i : MiddleIndex I)
    (ho : ordinary I.A (pt I i)) :
    key I s (mid I i) = place I.A (width I) (stride I) (pt I i) (s i) i.val := by
  have hn : pt I i ≠ center I.A := by
    intro h
    simp [h, ordinary, center] at ho
  simp [key, keyTag, block, midBlock, off, midOff, midPriority, hn, place, offset]

theorem ordinary_grid {I : Instance} (hg : Good I) (s : Sides I) (i : MiddleIndex I)
    (ho : ordinary I.A (pt I i)) :
    onGrid I.A (width I) (stride I) ⟨pt I i, key I s (mid I i), s i⟩ := by
  have hn : pt I i ≠ center I.A := by intro he; simp [he, ordinary, center] at ho
  refine ⟨ho,i.val,by have := i.isLt; unfold stride; omega,?_,pt_place s i ho⟩
  simpa [offset,midOff,midPriority,hn] using midOff_lt hg s i

theorem key_legal {I : Instance} (hg : Good I) (s : Sides I) (i : MiddleIndex I) :
    legalAt (grid I.A (width I) (width_pos I)) (pt I i) (key I s (mid I i)) := by
  rcases hg i with hc | ho
  · exact center_legal hg s i hc
  · obtain ⟨_,k,_,hk,he⟩ := ordinary_grid hg s i ho
    change key I s (mid I i) = place _ _ _ _ _ _ at he
    rw [he]
    exact (canonical_point ho (s i) (width_pos I) (by unfold offset; omega) hk).1

def canonical (I : Instance) (s : Sides I) := orderBy (key I s)

theorem canonical_compare {I : Instance} (hg : Good I) (s : Sides I) (u v : Fin I.size) :
    pos (canonical I s) u < pos (canonical I s) v ↔ key I s u < key I s v :=
  key_lt_iff _ (key_inj hg s) _ _

@[simp] theorem key_src (I : Instance) (s : Sides I) (i : Fin I.A) :
    key I s (src I i) = (grid I.A (width I) (width_pos I)).src i.val := by
  simp [key, keyTag, grid, block, off]

@[simp] theorem key_snk (I : Instance) (s : Sides I) (i : Fin I.A) :
    key I s (snk I i) = (grid I.A (width I) (width_pos I)).snk i.val := by
  simp [key, keyTag, grid, block, off]

theorem canonical_feasible {I : Instance} (hg : Good I) (s : Sides I) :
    Feasible I.graph (canonical I s) := by
  refine ⟨orderBy_perm _, ?_⟩
  intro u v huv
  rw [← id_tag I u, ← id_tag I v] at huv ⊢
  apply (canonical_compare hg s _ _).2
  revert huv
  generalize tag I u = tu
  generalize tag I v = tv
  cases tu <;> cases tv <;> intro huv <;> simp [Arc, Instance.graph, fromVertices, idOf, joins] at huv
  all_goals simp only [idOf, key_src, key_snk]
  case src.snk i j =>
    exact (grid I.A (width I) (width_pos I)).separated i.val j.val i.isLt j.isLt
  case src.mid i j =>
    exact (key_legal hg s j).1 i.val (by omega)
  case mid.snk i j =>
    exact (key_legal hg s i).2 j.val (by omega)

end Gamma.Reduction.Layout
