import RuntimeBound
import PointPacking
import LayoutSetup

/-! Polynomial bounds on integer magnitudes. The input threshold k is
restricted to the meaningful range 0 ≤ k ≤ n. Count and parameter bounds
below do not rely on a yes-instance or a feasible objective value. -/
namespace Gamma.Reduction.Runtime
open Layout Transfer
local notation "T" => Transfer.total
local notation "P" => Transfer.pairs

private theorem le_sum {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem tbound (xs : List α) (f : α → Nat) (c : Nat) (h : ∀ x ∈ xs, f x ≤ c) :
    T f xs ≤ xs.length*c := by simpa only [← total_const xs c] using total_mono h

private theorem pbound (xs : List α) (f : α → α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, f x y ≤ c) : P f xs ≤ xs.length*(xs.length*c) := by
  induction xs with
  | nil => simp [Transfer.pairs]
  | cons x xs ih =>
    have hh := tbound xs (f x) c (fun y hy => h x (by simp) y (by simp [hy]))
    have ht := ih (fun u hu v hv => h u (by simp [hu]) v (by simp [hv]))
    simp only [Transfer.pairs,List.length_cons,Nat.succ_mul,Nat.mul_add]
    omega

def chooseCap (n : Nat) := (n*n)*(n*n)
def HCap (n : Nat) := Size.half n*n + Size.L n*((n*n)*n)
def PCap (n : Nat) := HCap n + n*n
def MCap (n : Nat) := 100*(Size.U n+1)*(PCap n+1)^2*(n+1)
def targetCap (n : Nat) :=
  3*MCap n*(HCap n + Size.L n*chooseCap n) + MCap n*Size.L n
def verticesCap (n : Nat) := Size.cSize*(n+1)^57

def modelTarget (n : Nat) (E : Edges) :=
  3*Size.M n E*(Size.H n E + Size.L n*(E.map (fun (i,j) => choose2 (j-i))).sum) +
  Size.M n E * Size.L n

theorem param_bounds (g : Graph n) :
    let E := pairs g
    Size.H n E ≤ HCap n ∧ Size.P n E ≤ PCap n ∧ Size.M n E ≤ MCap n ∧
    (E.map (fun (i,j) => choose2 (j-i))).sum ≤ chooseCap n ∧
    modelTarget n E ≤ targetCap n := by
  let E := pairs g
  have he := Size.edge_bound g
  have hH : Size.H n E ≤ HCap n := by
    rw [Size.H_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Size.weights_bound g)) _
  have hP := Nat.add_le_add hH he
  change Size.P n E ≤ PCap n at hP
  have hM : Size.M n E ≤ MCap n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right hP 1) 2))
  have hC : (E.map (fun (i,j) => choose2 (j-i))).sum ≤ chooseCap n := by
    have h := le_sum E (fun (i,j) => choose2 (j-i)) (n*n) (fun e he => by
      obtain ⟨i,j⟩ := e
      change (i,j) ∈ pairs g at he
      rw [← weighted_pairs] at he
      obtain ⟨e,_,hh⟩ := List.mem_map.mp he
      have hj := congrArg Prod.snd hh
      have hv := e.v.isLt
      change e.v.val = j at hj
      have hd : j-i ≤ n := by omega
      have hh := Nat.mul_le_mul hd (show j-i-1 ≤ n by omega)
      unfold choose2
      dsimp only
      omega)
    exact Nat.le_trans h (Nat.mul_le_mul_right _ he)
  refine ⟨hH,hP,hM,hC,?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hM)
    (Nat.add_le_add hH (Nat.mul_le_mul_left _ hC))) (Nat.mul_le_mul_right _ hM)

theorem target_value (g : Graph n) (k : Nat) : target n k (pairs g) ≤ targetCap n := by
  apply Nat.le_trans _ (param_bounds g).2.2.2.2
  unfold target modelTarget
  dsimp only
  omega

def baseCap (V : Nat) :=
  V^2 + V*(V+V) + V^3 + V*(2*V^2) + V*(V*(V+V))

private theorem expandedBase_cap (I : Instance) (K : Nat) (hk : K ≤ Reduction.total I.middles)
    (hg : Good I) (V : Nat) (hv : I.size ≤ V) : expandedBase I K ≤ baseCap V := by
  have hA : I.A ≤ V := by unfold Instance.size at hv; omega
  have hm : (allIds I).length ≤ V := by
    simp only [allIds,List.length_finRange]
    unfold Instance.size at hv
    omega
  have hk' : K ≤ V := by unfold Instance.size at hv; omega
  have ha₂ := Nat.pow_le_pow_left hA 2
  have ha₃ := Nat.pow_le_pow_left hA 3
  have hq i := Nat.le_trans (qBound hg i) hA
  have hj i := Nat.le_trans (jBound hg i) hA
  have h₁ := Nat.le_trans (tbound (allIds I) (fun i => (pt I i).q+(pt I i).j) (V+V)
    (fun i _ => Nat.add_le_add (hq i) (hj i))) (Nat.mul_le_mul_right _ hm)
  have h₂ := Nat.le_trans (pbound (allIds I) (sharedID I) (V+V) (fun i _ j _ => by
    unfold sharedID shared
    exact Nat.add_le_add (Nat.le_trans (Nat.min_le_left _ _) (hq i))
      (Nat.le_trans (Nat.min_le_left _ _) (hj i))))
    (Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hm))
  have h₃ := Nat.mul_le_mul hk' (show 2*I.A^2-I.A ≤ 2*V^2 by omega)
  unfold expandedBase expandedArcs baseCap
  omega

def thresholdCap (n : Nat) :=
  let V := verticesCap n
  baseCap V + (5*V*V^2+1)^2 * targetCap n + 5*V*V^2

theorem threshold_value (g : Graph n) (k : Nat) :
    (reduction g k).threshold ≤ thresholdCap n := by
  let bs := points n (pairs g)
  let A := Size.U n+2
  let b := target n k (pairs g)
  let I := transfer A b bs
  let K := D A bs*Reduction.total bs*A
  let V := verticesCap n
  have hv : I.size ≤ V := Size.polynomial_bound g k
  have ha : A ≤ V := by
    change 2*A + Reduction.total I.middles ≤ V at hv
    omega
  have hm : Reduction.total I.middles ≤ V := by unfold Instance.size at hv; omega
  have ht : Reduction.total I.middles = K + D A bs*Reduction.total bs := total_actual _ _ _
  have h₀ : 1 ≤ D A bs := by unfold D; omega
  have h₁ : Reduction.total bs ≤ D A bs * Reduction.total bs := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Reduction.total bs) h₀
  have h₂ : D A bs*Reduction.total bs ≤ V := by omega
  have hD : D A bs ≤ 5*V*V^2+1 := Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_trans h₁ h₂)) (Nat.pow_le_pow_left ha 2)) 1
  have hc := classified_transfer (A:=A) (b:=b) (bs:=bs) (ordinary_points g)
  have hb := expandedBase_cap I K (by omega) (good_of_classified hc) V hv
  rw [base_actual] at hb
  have hs : slack A bs ≤ 5*V*V^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 5 h₂) (Nat.pow_le_pow_left ha _)
  have hq := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (target_value g k)
  change (transfer A b bs).threshold ≤ baseCap V + (5*V*V^2+1)^2 * targetCap n + 5*V*V^2
  rw [threshold_eq]
  change D A bs^2*b ≤ _ at hq
  omega

end Gamma.Reduction.Runtime
