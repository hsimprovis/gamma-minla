import CapMachineTilt
import CapFront

/-! Bounded arithmetic programs for all pair corrections, the scale,
the endpoint potential and its values between consecutive blocks. -/
namespace Cap.Machine.Env.Front
open Layout
variable {X V : Type} {n e : X → Nat} {R : Nat}
variable {A : Env X V} {P : ∀ x, Source (n x) (e x) R} (F : A.Front P)

include F

theorem price (i : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val) :
    A.Good (fun x => (P x).W.price (i x)) :=
  (Good.const A 2).mul ((F.a i hi).int.add (F.b i hi).int)

theorem coeff (i j : ∀ x, Fin (P x).m)
    (hi : A.GN fun x => (i x).val) (hj : A.GN fun x => (j x).val) :
    A.Good (fun x => (P x).W.coeff (i x) (j x)) :=
  ((((F.a j hj).int.sub (F.a i hi).int).add (F.b j hj).int).sub (F.b i hi).int)

theorem cross (i j : ∀ x, Fin (P x).m)
    (hi : A.GN fun x => (i x).val) (hj : A.GN fun x => (j x).val) :
    A.GP (fun x => (P x).W.cross (i x) (j x)) :=
  ((F.a i hi).lt (F.a j hj)).and
    (((F.a j hj).lt (F.b i hi)).and ((F.b i hi).lt (F.b j hj)))

theorem first (i j : ∀ x, Fin (P x).m)
    (hi : A.GN fun x => (i x).val) (hj : A.GN fun x => (j x).val) :
    A.Good (fun x => (P x).W.first (i x) (j x)) :=
  Good.ite ((F.a i hi).lt (F.a j hj))
    (Good.ite ((F.a j hj).lt (F.b i hi))
      (Good.ite ((F.b i hi).lt (F.b j hj)) (F.coeff i j hi hj)
        ((F.price j hj).sub (F.price i hi))) (Good.const A 0)) (Good.const A 0)

theorem second (i j : ∀ x, Fin (P x).m)
    (hi : A.GN fun x => (i x).val) (hj : A.GN fun x => (j x).val) :
    A.Good (fun x => (P x).W.second (i x) (j x)) := by
  unfold Windows.second
  apply Good.ite (F.cross i j hi hj) _ (Good.const A 0)
  apply Good.congr ((Good.const A 0).sub (F.coeff i j hi hj))
  intro x; exact Int.zero_sub _

theorem lin (i : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val) :
    A.Good (fun x => (P x).W.lin (P x).G.unary (i x)) := by
  let m := fun x => (P x).m
  have idx := GN.index A m
  unfold Windows.lin
  apply Good.add
  · apply Good.add (F.unary i hi)
    apply Good.sum F.mobile
    exact (F.lift m).first (fun y => i y.1) (fun y => y.2) (hi.lift m) idx
  · apply Good.sum F.mobile
    exact (F.lift m).second (fun y => y.2) (fun y => i y.1) idx (hi.lift m)

theorem C : A.GN (fun x => (P x).W.C (P x).G.unary) := by
  let m := fun x => (P x).m
  have hl := (F.lift m).lin (fun y => y.2) (GN.index A m)
  unfold GN
  simp only [Windows.C_as_sum]
  apply Good.sum F.mobile
  apply Good.congr (hl.max ((Good.const (A.bind m) 0).sub hl))
  intro y; dsimp only; omega

theorem scale : A.GN (fun x => (P x).W.scale (P x).G.unary) :=
  (((GN.const A 2).mul F.C).add (((GN.const A 8).mul F.span).mul F.mobile)).add (GN.const A 1)

theorem tilt (k : X → Nat) (hk : A.GN k) :
    A.Good (fun x => (P x).W.tilt (P x).G.unary (k x)) := by
  let m := fun x => (P x).m
  have idx := GN.index A m
  have sel := ((F.lift m).a (fun y => y.2) idx).eq (hk.lift m)
  have val : A.Good (fun x => sum (P x).m fun i =>
      if (P x).W.a i = k x then (P x).W.lin (P x).G.unary i else 0) := by
    apply Good.sum F.mobile
    exact Good.ite sel ((F.lift m).lin (fun y => y.2) idx) (Good.const _ 0)
  have cnt : A.Good (fun x => sum (P x).m fun i =>
      if (P x).W.a i = k x then 1 else 0) := by
    apply Good.sum F.mobile
    exact Good.ite sel (Good.const _ 1) (Good.const _ 0)
  apply Good.congr ((val.div cnt).sub (((Good.const A 0).sub val).div cnt))
  intro x
  exact (P x).W.tilt_as_sum _ ((P x).G.unary_eq (P x).wide (P x).valid) (k x)

theorem pot (t : X → Nat) (ht : A.GN t) :
    A.Good (fun x => (P x).W.pot (P x).G.unary (t x)) := by
  have q := ht.div F.scale
  unfold Windows.pot
  apply Good.ite ((ht.mod F.scale).eq (GN.const A 0))
  · exact (((Good.const A 2).mul q.int).mul ht.int).add (F.tilt _ q)
  · apply Good.congr ((Good.const A 0).sub F.scale.int)
    intro x; exact Int.zero_sub _

end Cap.Machine.Env.Front
