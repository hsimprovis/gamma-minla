import CapEnergyDefs

namespace Gamma.CapEnergy.Network
variable {α : Type} {n e : Nat}

theorem sumMono (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sumConst (l : List α) (m : Int) :
    (l.map fun _ => m).sum = (l.length : Int) * m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Int.add_mul, Int.add_comm]

theorem sumPlus (l : List α) (f g : α → Int) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sumScale (l : List α) (w : Int) (f : α → Int) :
    (l.map fun i => w * f i).sum = w * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Int.mul_add]

variable (N : Network n e)

theorem scale (h : N.Valid) :
    N.baseSum + (n : Int) < N.H ∧ 2*N.U < N.H := by
  have hl : N.edges.length = e := by simp [edges]
  have hc := sumMono N.edges (fun f => (f.w : Int)) (fun _ => ((2*N.D : Nat) : Int)) (by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    have hh := h.coeff t
    simp only [Port.toEdge]
    omega)
  rw [sumConst, hl, ← Int.natCast_mul] at hc
  have hm : n + e + 1 ≤ (n + e + 1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hn := Nat.le_mul_of_pos_left ((n+e+1)^2) h.pos
  have he := Nat.mul_le_mul_left N.D (show e ≤ (n+e+1)^2 by omega)
  have hu := Nat.mul_le_mul_left N.D (Nat.pow_le_pow_left (show e ≤ n+e+1 by omega) 2)
  rw [Nat.mul_comm e, Nat.mul_assoc] at hc
  unfold baseSum H U
  rw [Nat.mul_assoc 8, Nat.mul_assoc 2 N.D]
  omega

/-- Average over all ordered pairs of indices. In the even rows each
index occurs H times, and likewise for the odd rows. This avoids assuming
that an optimum was uniform before rounding. -/
theorem lift_lower (h : N.Valid) (p : N.Bits) (z : Fin e → Bool) (M : Int)
    (hl : ∀ x y, M ≤ N.pairCost x y z) :
    (N.H : Int) * M + N.noise z ≤ N.energy p z := by
  let r := List.finRange N.H
  let a := fun i => N.evenCost (N.row p i) z
  let b := fun j => N.oddCost (N.row p j) z
  let c := fun i j => N.pathCost (N.row p i) (N.row p j)
  have hr : r.length = N.H := List.length_finRange
  have hh : 0 < (N.H : Int) := by have := (N.scale h).2; omega
  have rowBound (i : Fin N.H) :
      (N.H : Int) * M ≤ N.H * (a i + (r.map (c i)).sum) + (r.map b).sum := by
    have rowLe := sumMono r (fun _ => M)
      (fun j => a i + b j + N.H * c i j) (fun j _ => hl _ _)
    rw [sumConst, sumPlus, sumPlus, sumConst, sumScale, hr] at rowLe
    rw [Int.mul_add]
    omega
  have total := sumMono r (fun _ => (N.H : Int) * M)
    (fun i => N.H * (a i + (r.map (c i)).sum) + (r.map b).sum) (fun i _ => rowBound i)
  rw [sumConst, sumPlus, sumScale, sumConst, hr, ← Int.mul_add, sumPlus] at total
  have res := Int.le_of_mul_le_mul_left total hh
  change (N.H : Int) * M + N.noise z ≤
    (r.map fun i => a i + b i + (r.map (c i)).sum).sum + N.noise z
  rw [sumPlus, sumPlus]
  omega

theorem lift_upper (x : Row n) (z : Fin e → Bool) :
    N.energy (fun v t _ => x v t) z = N.H * N.pairCost x x z + N.noise z := by
  have eq (i : Fin N.H) : N.row (fun v t _ => x v t) i = x := rfl
  simp only [energy, pairCost, eq, sumConst, List.length_finRange]

end Gamma.CapEnergy.Network
