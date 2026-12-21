import CapObjective
import CapWeightSize

/-!
Clipping uses positivity and a bound valid for *every* linear extension.
In particular, an arbitrarily large target in the input does not inflate
the magnitude of either output threshold.
-/
namespace Cap.Windows
variable {m d : Nat} {V : Windows m d}

def thresholdPoly (n : Nat) := (n+1) * (n * (20 * (n+1)^2))
def clip (m d : Nat) (b : Int) : Int := max 0 (min b (thresholdPoly (m+d) : Int))

theorem clip_bounds (m d : Nat) (b : Int) :
    0 ≤ clip m d b ∧ clip m d b ≤ thresholdPoly (m+d) := by
  unfold clip; omega

theorem thresholdPoly_mono {a b : Nat} (h : a ≤ b) : thresholdPoly a ≤ thresholdPoly b := by
  have h' := Nat.add_le_add_right h 1
  exact Nat.mul_le_mul h' (Nat.mul_le_mul h (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h' 2)))

private theorem j_le (f g : Job m d → Int) (h : ∀ i, f i ≤ g i) :
    jSum f ≤ jSum g :=
  Int.add_le_add (smono fun i => h (.inl i)) (smono fun i => h (.inr i))

private theorem j_const (k : Int) :
    jSum (fun _ : Job m d => k) = ((m:Int)+d)*k := by
  simp only [jSum,sconst,Int.add_mul]

namespace Ext
variable (E : V.Ext)

theorem objective_positive (hd : 0 < d) {p w : Job m d → Int}
    (hp : ∀ i, 1 ≤ p i) (hw : ∀ i, 1 ≤ w i) :
    0 < E.objective p w := by
  have hc (i : Job m d) : 1 ≤ E.completion p i := by
    have h := j_le (fun _ => 0) (fun j => E.prev j i * p j) fun j =>
      Int.mul_nonneg (by unfold prev; split <;> omega) (by have := hp j; omega)
    rw [j_const,Int.mul_zero] at h
    have := hp i
    unfold completion
    omega
  have h := j_le (fun _ => 1) (fun i => w i * E.completion p i) (by
    intro i
    have h := Int.mul_le_mul_of_nonneg_left (hc i) (show 0 ≤ w i by have := hw i; omega)
    rw [Int.mul_one] at h
    exact Int.le_trans (hw i) h)
  rw [j_const,Int.mul_one] at h
  unfold objective
  omega

theorem objective_bounds (hd : 0 < d) (w : Job m d → Int)
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 20*((m:Int)+d+1)^2) :
    (0 < E.objective ones w ∧ E.objective ones w ≤ thresholdPoly (m+d)) ∧
    (0 < E.objective w ones ∧ E.objective w ones ≤ thresholdPoly (m+d)) := by
  have hw' := fun i => (hw i).1
  have ho : ∀ i : Job m d, 1 ≤ ones i := fun _ => Int.le_refl _
  have ha := E.objective_positive hd ho hw'
  have hb := E.objective_positive hd hw' ho
  have h := j_le w (fun _ => 20*((m:Int)+d+1)^2) fun i => (hw i).2
  rw [j_const] at h
  have total := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (m:Int)+d+1 by omega)
  rw [← E.dual_objective] at total
  simp only [thresholdPoly,Int.natCast_mul,Int.natCast_add,Int.natCast_pow,
    Int.cast_ofNat_Int]
  omega

end Ext

theorem clip_iff {p w : Job m d → Int} (b : Int)
    (h : ∀ E : V.Ext, 0 < E.objective p w ∧ E.objective p w ≤ thresholdPoly (m+d)) :
    (∃ E : V.Ext, E.objective p w ≤ b) ↔
      ∃ E : V.Ext, E.objective p w ≤ clip m d b := by
  apply exists_congr
  intro E
  have := h E
  unfold clip
  omega

variable (W : Windows m d) (u : Fin m → Int) (T : Windows m (d * W.scale u))

theorem clip_weighted (hd : 0 < d) (b : Int) :
    (∃ E : T.Ext, E.objective ones (W.weights u) ≤ b) ↔
    ∃ E : T.Ext, E.objective ones (W.weights u) ≤ clip m (d * W.scale u) b := by
  apply clip_iff
  intro E
  exact (E.objective_bounds (Nat.mul_pos hd (W.positive u)) _ fun i => by
    have := W.weights_bounds u hd i
    unfold shift at this
    omega).1

theorem clip_unweighted (hd : 0 < d) (b : Int) :
    (∃ E : T.Ext, E.objective (W.durations u) ones ≤ b) ↔
    ∃ E : T.Ext, E.objective (W.durations u) ones ≤ clip m (d * W.scale u) b := by
  apply clip_iff
  intro E
  exact (E.objective_bounds (Nat.mul_pos hd (W.positive u)) _ fun i => by
    have := W.durations_bounds u hd i
    unfold shift at this
    omega).2

end Cap.Windows
