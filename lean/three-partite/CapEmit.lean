import CapMachineGuard
import CapInitial
import CapInstance

namespace Cap.Machine.Env.Front
open Layout Windows
variable {X V : Type} {n e : X → Nat} {R : Nat}
variable {A : Env X V} {P : ∀ x, Source (n x) (e x) R} (F : A.Front P)
include F

theorem guards : A.GN (fun x => (P x).guards) := F.span.mul F.scale
theorem lo (i : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val) :
    A.GN fun x => (P x).order.a (i x) := (F.a i hi).mul F.scale
theorem hi (i : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val) :
    A.GN fun x => (P x).order.b (i x) := (F.b i hi).mul F.scale
theorem shift : A.Good fun x => (P x).W.shift (P x).G.unary := by
  have S := (F.mobile.int.add F.guards.int).add (Good.const A 1)
  apply Good.congr ((Good.const A 10).mul (S.mul S))
  intro x; simp only [Windows.shift,Source.guards, Int.pow_succ,Int.pow_zero,Int.one_mul]

theorem signedGuard (i : ∀ x, Fin (P x).guards) (h : A.GN fun x => (i x).val) :
    A.Good fun x => (P x).W.signed (P x).G.unary (.inr (i x)) :=
  (F.pot _ (h.add (GN.const A 1))).sub (F.pot _ h)
theorem w (i : ∀ x, Fin (P x).m) (h : A.GN fun x => (i x).val) :
    A.Good fun x => (P x).weight (.inl (i x)) := F.shift.add (F.price i h)
theorem p (i : ∀ x, Fin (P x).m) (h : A.GN fun x => (i x).val) :
    A.Good fun x => (P x).duration (.inl (i x)) := F.shift.sub (F.price i h)
theorem guardW (i : ∀ x, Fin (P x).guards) (h : A.GN fun x => (i x).val) :
    A.Good fun x => (P x).weight (.inr (i x)) := F.shift.add (F.signedGuard i h)
theorem guardP (i : ∀ x, Fin (P x).guards) (h : A.GN fun x => (i x).val) :
    A.Good fun x => (P x).duration (.inr (i x)) := F.shift.sub (F.signedGuard i h)

theorem allPrices : A.Good fun x => jSum ((P x).W.signed (P x).G.unary) := by
  unfold jSum
  apply Good.add
  · apply Good.sum F.mobile
    exact (F.lift (fun x => (P x).m)).price (fun y => y.2) (GN.index A (fun x => (P x).m))
  · apply Good.sum F.guards
    exact (F.lift (fun x => (P x).guards)).signedGuard (fun y => y.2) (GN.index A (fun x => (P x).guards))

theorem fixed : A.Good fun x => (P x).W.fixed (P x).G.unary := by
  unfold Windows.fixed
  apply Good.add
  · apply Good.sum F.mobile
    exact ((F.lift (fun x => (P x).m)).price (fun y => y.2) (GN.index A (fun x => (P x).m))).add ((F.pot _ F.guards).lift (fun x => (P x).m))
  · let r := fun x => (P x).guards
    apply Good.sum F.guards
    apply Good.mul ((F.lift r).signedGuard (fun y => y.2) (GN.index A r))
    apply Good.add (Good.const _ 1)
    apply Good.sum (F.guards.lift r)
    exact Good.ite ((GN.index (A.bind r) (fun x => r x.1)).lt ((GN.index A r).lift (fun x => r x.1))) (Good.const _ 1) (Good.const _ 0)

theorem offset : A.Good fun x => (P x).W.offset (P x).G.unary := by
  unfold Windows.offset
  refine Good.add (Good.add F.fixed ?_) F.basePairs
  apply Good.sum F.mobile
  let r := fun x => (P x).m
  have H := F.lift r
  have l := H.lo (fun y => y.2) (GN.index A r)
  exact ((H.price (fun y => y.2) (GN.index A r)).mul l.int).sub (H.pot _ l)

theorem triangle : A.Good fun x => triangleSum (P x).m (P x).guards := by
  have S := F.mobile.add F.guards
  apply Good.congr ((S.mul (S.add (GN.const A 1))).div (GN.const A 2)).int
  intro x; simp [triangleSum, Int.natCast_ediv]

theorem wRaw (k : X → Nat) (hk : A.GN k) : A.Good fun x => (P x).wRaw (k x) :=
  ((F.offset.add (F.bound hk)).sub F.energyZero).add (F.shift.mul F.triangle)

theorem uRaw (k : X → Nat) (hk : A.GN k) : A.Good fun x => (P x).uRaw (k x) :=
  (F.wRaw k hk).sub (((F.mobile.int.add F.guards.int).add (Good.const _ 1)).mul F.allPrices)

theorem cap : A.GN fun x => thresholdPoly ((P x).m + (P x).guards) := by
  have S := F.mobile.add F.guards
  have B := S.add (GN.const A 1)
  apply GN.congr (B.mul (S.mul ((GN.const A 20).mul (B.mul B))))
  intro x; simp [thresholdPoly,Nat.pow_two]

theorem weighted (k : X → Nat) (hk : A.GN k) : A.Good fun x => (P x).weighted (k x) :=
  (Good.const _ 0).max ((F.wRaw k hk).min F.cap.int)
theorem unweighted (k : X → Nat) (hk : A.GN k) : A.Good fun x => (P x).unweighted (k x) :=
  (Good.const _ 0).max ((F.uRaw k hk).min F.cap.int)
end Cap.Machine.Env.Front
