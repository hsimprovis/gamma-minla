import CapInstance
import CapReal
namespace Cap.Layout.Source
open Windows
variable {n e R : Nat} (P : Source n e R)

theorem signed_yes (k : Nat) :
    P.HasIS k ↔ ∃ E : P.order.Ext,
      E.objective ones (P.W.signed P.G.unary) ≤ P.W.target P.G.unary (P.G.network.bound k) := by
  exact (P.hasIS_iff k).trans ((P.enum.threshold rfl P.valid k).trans
    (P.W.reduction _ (P.G.unary_eq P.wide P.valid) _))

theorem weighted_yes (k : Nat) :
    P.HasIS k ↔ P.order.YesReal ones P.weight (P.weighted k) := by
  have hw (i) : 1 ≤ P.weight i := (P.W.weights_bounds P.G.unary P.positive i).1
  rw [← yes_real_iff P.order ones P.weight (P.weighted k) (fun _ => Int.le_refl _) hw (clip_bounds P.m P.guards _).1,
      signed_yes]
  refine Iff.trans ?_ (P.W.clip_weighted P.G.unary P.order P.positive (P.wRaw k))
  apply exists_congr; intro E
  have eq : P.W.weights P.G.unary = (fun j => P.W.signed P.G.unary j + P.W.shift P.G.unary) :=
    funext fun _ => Int.add_comm _ _
  rw [eq,Ext.shift]; unfold wRaw guards; omega

theorem unweighted_yes (k : Nat) :
    P.HasIS k ↔ P.order.YesReal P.duration ones (P.unweighted k) := by
  have hp (i) : 1 ≤ P.duration i := (P.W.durations_bounds P.G.unary P.positive i).1
  rw [← yes_real_iff P.order P.duration ones (P.unweighted k) hp (fun _ => Int.le_refl _) (clip_bounds P.m P.guards _).1,
      signed_yes]
  refine Iff.trans ?_ (P.W.clip_unweighted P.G.unary P.order P.positive (P.uRaw k))
  apply exists_congr; intro E
  unfold durations
  rw [Ext.unweighted]; unfold uRaw wRaw guards; omega

structure Certified (k : Nat) : Prop where
  size : P.m + P.guards ≤ jobPoly (n+e+R+1)
  dimensions : P.order.Band R
  entries : ∀ i, (1 ≤ P.weight i ∧ P.weight i ≤ 20*((P.m : Int)+P.guards+1)^2) ∧
    (1 ≤ P.duration i ∧ P.duration i ≤ 20*((P.m : Int)+P.guards+1)^2)
  wBound : 0 ≤ P.weighted k ∧ P.weighted k ≤ thresholdPoly (P.m+P.guards)
  uBound : 0 ≤ P.unweighted k ∧ P.unweighted k ≤ thresholdPoly (P.m+P.guards)
  first : P.HasIS k ↔ P.order.YesReal ones P.weight (P.weighted k)
  second : P.HasIS k ↔ P.order.YesReal P.duration ones (P.unweighted k)

theorem certified (k : Nat) : P.Certified k := by
  refine ⟨P.jobBound,P.G.corrected.scaled_band _ P.valid P.wide P.correctedEnum P.tri,
    ?_,clip_bounds _ _ _,clip_bounds _ _ _,P.weighted_yes k,P.unweighted_yes k⟩
  intro i
  have hw := P.W.weights_bounds P.G.unary P.positive i
  have hp := P.W.durations_bounds P.G.unary P.positive i
  unfold weight duration guards; unfold shift at hw hp; omega
end Cap.Layout.Source
#print axioms Cap.Layout.Source.certified
