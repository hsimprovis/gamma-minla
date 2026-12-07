import Reduction
import PairBounds

/-! Numbered vertices, their partition, and the frame of any feasible order. -/
namespace Gamma.Reduction.Layout
open Transfer

inductive Tag (I : Instance) where
  | src (i : Fin I.A)
  | snk (i : Fin I.A)
  | mid (i : Fin (Reduction.total I.middles))
  deriving DecidableEq

def src (I : Instance) (i : Fin I.A) : Fin I.size :=
  ⟨i.val, by have := i.isLt; unfold Instance.size; omega⟩

def snk (I : Instance) (i : Fin I.A) : Fin I.size :=
  ⟨I.A+i.val, by have := i.isLt; unfold Instance.size; omega⟩

def mid (I : Instance) (i : Fin (Reduction.total I.middles)) : Fin I.size :=
  ⟨2*I.A+i.val, by have := i.isLt; unfold Instance.size; omega⟩

def idOf (I : Instance) : Tag I → Fin I.size
  | .src i => src I i
  | .snk i => snk I i
  | .mid i => mid I i

def tag (I : Instance) (v : Fin I.size) : Tag I :=
  if h : v.val < I.A then .src ⟨v.val,h⟩
  else if ht : v.val < 2*I.A then .snk ⟨v.val-I.A,by omega⟩
  else .mid ⟨v.val-2*I.A,by have hi := v.isLt; unfold Instance.size at hi; omega⟩

@[simp] theorem tag_src (I : Instance) (i : Fin I.A) : tag I (src I i) = .src i := by
  simp [tag, src, i.isLt]

@[simp] theorem tag_snk (I : Instance) (i : Fin I.A) : tag I (snk I i) = .snk i := by
  have := i.isLt
  simp [tag, snk, show ¬ I.A+i.val<I.A by omega, show I.A+i.val<2*I.A by omega]

@[simp] theorem tag_mid (I : Instance) (i : Fin (Reduction.total I.middles)) :
    tag I (mid I i) = .mid i := by
  simp [tag, mid, show ¬ 2*I.A+i.val<I.A by omega, show ¬2*I.A+i.val<2*I.A by omega]

@[simp] theorem tag_id (I : Instance) (t : Tag I) : tag I (idOf I t) = t := by
  cases t <;> simp [idOf]

@[simp] theorem id_tag (I : Instance) (v : Fin I.size) : idOf I (tag I v) = v := by
  unfold tag
  split <;> (try split) <;> apply Fin.ext <;> simp [idOf, src, snk, mid] <;> omega

def pointAt : List Block → Nat → Point
  | [], _ => ⟨0,0⟩
  | b :: bs, i => if i < b.count then ⟨b.q,b.j⟩ else pointAt bs (i-b.count)

def pt (I : Instance) (i : Fin (Reduction.total I.middles)) : Point :=
  pointAt I.middles i.val

theorem findMiddle_eq (bs : List Block) (i : Nat) :
    findMiddle bs i = .middle (pointAt bs i).q (pointAt bs i).j := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp only [findMiddle, pointAt]; split <;> simp [ih]

@[simp] theorem vertex_src (I : Instance) (v : Fin I.A) :
    I.vertex (src I v) = .source (v.val+1) := by simp [Instance.vertex,src,v.isLt]

@[simp] theorem vertex_snk (I : Instance) (v : Fin I.A) :
    I.vertex (snk I v) = .sink (v.val+1) := by
  have := v.isLt
  simp [Instance.vertex, snk, show ¬ I.A+v.val<I.A by omega, show I.A+v.val<2*I.A by omega]

@[simp] theorem vertex_mid (I : Instance) (v : Fin (Reduction.total I.middles)) :
    I.vertex (mid I v) = .middle (pt I v).q (pt I v).j := by
  simp [Instance.vertex, mid, findMiddle_eq, pt, show ¬2*I.A+v.val<I.A by omega, show ¬2*I.A+v.val<2*I.A by omega]

def frame {I : Instance} {p : Order I.size} (hp : Feasible I.graph p) : Frame where
  A := I.A
  src x := if h : x < I.A then pos p (src I ⟨x,h⟩) else 0
  snk x := if h : x < I.A then pos p (snk I ⟨x,h⟩) else 0
  separated := by
    intro x y hx hy
    simp only [dif_pos hx, dif_pos hy]
    apply hp.2
    simp [Arc, Instance.graph, fromVertices, joins]

theorem mid_legal {I : Instance} {p : Order I.size} (hp : Feasible I.graph p)
    (i : Fin (Reduction.total I.middles)) (hq : (pt I i).q ≤ I.A) (hj : (pt I i).j ≤ I.A) :
    legalAt (frame hp) (pt I i) (pos p (mid I i)) := by
  constructor <;> intro t ht
  · have h : t < I.A := by omega
    simp only [frame, dif_pos h]
    apply hp.2
    simp [Arc, Instance.graph, fromVertices, joins]
    omega
  · have h : t < I.A := by omega
    simp only [frame, dif_pos h]
    apply hp.2
    simp [Arc, Instance.graph, fromVertices, joins]
    omega

end Gamma.Reduction.Layout
