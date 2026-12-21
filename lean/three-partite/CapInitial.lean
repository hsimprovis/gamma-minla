import CapFront
import CapSigned

namespace Cap.Machine.Env.Front
open Layout
variable {X V : Type} {n e : X → Nat} {R : Nat}
variable {A : Env X V} {P : ∀ x, Source (n x) (e x) R} (F : A.Front P)
include F

private theorem pairEarly (i j : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val)
    (hj : A.GN fun x => (j x).val) :
    A.Good (fun x => (P x).W.pair Windows.zero (i x) (j x)) := by
  have ai := F.a i hi
  have aj := F.a j hj
  have bi := F.b i hi
  have bj := F.b j hj
  simp only [Windows.pair,Windows.zero,and_true]
  apply Good.ite
  · exact (ai.lt aj).and ((aj.lt bi).and (bi.lt bj))
  · exact ((aj.int.sub ai.int).add bj.int).sub bi.int
  · exact Good.const A 0

private theorem pairBase (i j : ∀ x, Fin (P x).m) (hi : A.GN fun x => (i x).val)
    (hj : A.GN fun x => (j x).val) :
    A.Good (fun x => (P x).W.basePair (i x) (j x)) := by
  have ai := F.a i hi
  have aj := F.a j hj
  unfold Windows.basePair
  apply Good.ite
  · exact (aj.lt ai).or ((aj.eq ai).and (hj.lt hi))
  · exact (Good.const A 2).mul (ai.int.add (F.b i hi).int)
  · exact Good.const A 0

theorem energyZero : A.Good fun x => (P x).W.energy (P x).G.unary Windows.zero := by
  let r := fun x => (P x).m
  let s := fun y : Sigma (fun x => Fin (r x)) => r y.1
  simp only [Windows.energy,Windows.zero,Bool.false_eq_true,↓reduceIte,Int.zero_add]
  apply Good.sum F.mobile
  apply Good.sum (F.mobile.lift r)
  exact ((F.lift r).lift s).pairEarly (fun y => y.1.2) (fun y => y.2)
    ((GN.index A r).lift s) (GN.index (A.bind r) s)

theorem basePairs :
    A.Good fun x => sum (P x).m (fun j => sum (P x).m ((P x).W.basePair j)) := by
  let r := fun x => (P x).m
  let s := fun y : Sigma (fun x => Fin (r x)) => r y.1
  apply Good.sum F.mobile
  apply Good.sum (F.mobile.lift r)
  exact ((F.lift r).lift s).pairBase (fun y => y.1.2) (fun y => y.2)
    ((GN.index A r).lift s) (GN.index (A.bind r) s)
end Cap.Machine.Env.Front
