import CapFrontRaw
import CapDSL
namespace Cap.Machine.Env
open Layout
variable {X V : Type} {n e : X → Nat} {R : Nat}
structure Front (A : Env X V) (P : ∀ x, Source (n x) (e x) R) : Prop where
  n_eq : ∀ x, (A.input x).n = n x
  e_eq : ∀ x, (A.input x).e = e x
  u_eq : ∀ x (f : Fin (e x)), (A.input x).u f.val = ((P x).u f).val
  v_eq : ∀ x (f : Fin (e x)), (A.input x).v f.val = ((P x).v f).val

namespace Front
variable {A : Env X V} {P : ∀ x, Source (n x) (e x) R} (F : A.Front P)

theorem ofSource {k : X → Nat} (h : ∀ x, A.input x = Input.ofSource (P x) (k x)) :
    A.Front P := by
  constructor <;> intros <;> simp [h,Input.ofSource]

include F
theorem lift (r : X → Nat) :
    (A.bind r).Front (n:=fun y => n y.1) (e:=fun y => e y.1) (fun y => P y.1) :=
  ⟨fun x => F.n_eq x.1, fun x => F.e_eq x.1, fun x => F.u_eq x.1, fun x => F.v_eq x.1⟩

theorem nv : A.GN n := (GN.n A).congr F.n_eq
theorem ne : A.GN e := (GN.e A).congr F.e_eq

theorem last : A.GN (fun x => (P x).last) :=
  ((GN.const A 2).mul F.nv).mul (GN.const A (2*R))

theorem span : A.GN (fun x => (P x).D) :=
  (GN.const A 4).mul (F.nv.mul (F.last.add (GN.const A 2)))

theorem copies : A.GN (fun x => (P x).N.H) := by
  have t := (F.nv.add F.ne).add (GN.const A 1)
  apply GN.congr (((GN.const A 8).mul F.span).mul (t.mul t))
  intro x
  simp only [Gamma.CapEnergy.Network.H,Nat.pow_two]
  rfl

theorem width : A.GN (fun x => Raw.width (P x)) :=
  (F.last.add (GN.const A 1)).mul F.copies

theorem splitAt : A.GN (fun x => Raw.splitAt (P x)) := F.nv.mul F.width

theorem mobile : A.GN (fun x => (P x).m) := F.splitAt.add F.ne

theorem start {u v : X → Nat} (hu : A.GN u) (hv : A.GN v) :
    A.GN (fun x => Raw.start (P x) (u x) (v x)) :=
  (hu.mul (F.last.add (GN.const A 2))).add
    (((((GN.const A 2).mul F.nv).sub (GN.const A 1)).sub hv).mul (GN.const A (2*R)))

theorem finish {u v : X → Nat} (hu : A.GN u) (hv : A.GN v) :
    A.GN (fun x => Raw.finish (P x) (u x) (v x)) :=
  (hv.mul (F.last.add (GN.const A 2))).add
    ((((F.nv.sub (GN.const A 1)).sub hu).mul (GN.const A (2*R))).add (GN.const A 1))

theorem endpoint {i : X → Nat} (hi : A.GN i) (right : Bool) :
    A.GN (fun x => Raw.endpoint (P x) (A.input x) right (i x)) := by
  have hf := hi.sub F.splitAt
  have hs := (hi.div F.width).mul (F.last.add (GN.const A 2))
  have ht := (hi.mod F.width).div F.copies
  have hq := (GN.const A 4).mul (hs.add ht)
  cases right
  · exact GN.ite (hi.lt F.splitAt) (hq.add (GN.const A 1))
      (((GN.const A 4).mul (F.start hf.readU hf.readV)).add (GN.const A 4))
  · exact GN.ite (hi.lt F.splitAt) (hq.add (GN.const A 7))
      (((GN.const A 4).mul (F.finish hf.readU hf.readV)).add (GN.const A 4))

theorem a (i : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val) :
    A.GN (fun x => (P x).W.a (i x)) :=
  (F.endpoint hi false).congr fun x => (Raw.endpoints (P x) _ (F.u_eq x) (F.v_eq x) (i x)).1

theorem b (i : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val) :
    A.GN (fun x => (P x).W.b (i x)) :=
  (F.endpoint hi true).congr fun x => (Raw.endpoints (P x) _ (F.u_eq x) (F.v_eq x) (i x)).2

theorem fee (f : ∀ x, Fin (e x)) (hf : A.GN fun x => (f x).val) :
    A.GN (fun x => Raw.fee (P x) (f x)) := by
  have hu := hf.readU.congr (fun x => F.u_eq x (f x))
  have hv := hf.readV.congr (fun x => F.v_eq x (f x))
  exact (GN.const A 4).mul ((F.finish hu hv).sub (F.start hu hv))

theorem bound {k : X → Nat} (hk : A.GN k) :
    A.Good (fun x => (P x).G.network.bound (k x)) := by
  simp only [Raw.bound]
  apply Good.add
  · apply Good.sub
    · apply Good.mul F.copies.int
      apply Good.sum F.ne
      exact ((F.lift e).fee (fun y => y.2) (GN.index A e)).int
    · exact F.copies.int.mul hk.int
  · exact (F.copies.div (GN.const A 2)).int

theorem unary (i : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val) :
    A.Good (fun x => (P x).G.unary (i x)) := by
  have hv := (hi.div F.width).lift e
  have hf := GN.index A e
  have left := hf.readU.congr (fun x => F.u_eq x.1 x.2)
  have right := hf.readV.congr (fun x => F.v_eq x.1 x.2)
  have w := ((F.lift e).fee (fun y => y.2) hf).int
  have hz := Good.const (A.bind e) 0
  simp only [← Raw.unary, Raw.correction]
  apply Good.ite
  · exact (hi.lt F.splitAt).and (((hi.mod F.width).div F.copies).eq (GN.const A 0))
  · apply Good.sub _ (Good.const A 1)
    apply Good.sum F.ne
    exact (Good.ite (hv.eq left) w hz).add (Good.ite (hv.eq right) w hz)
  · exact Good.const A 0

end Front
end Cap.Machine.Env
