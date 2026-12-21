import CapRound
import CapWeight
namespace Cap.Windows
open Classical
variable {m d : Nat}

private theorem app (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Int.add_assoc]
private theorem cast {n : Nat} (x : Fin n) : x.castSucc.val = x.val := rfl
theorem prefixSum (f : Nat → Int) (k : Nat) (hk : k ≤ d) :
    sum d (fun t => if t.val < k then f (t.val+1) - f t.val else 0) = f k - f 0 := by
  induction d generalizing k with
  | zero => have : k = 0 := by omega
            simp [this, sum, tot]
  | succ d ih =>
    simp only [sum,tot,List.finRange_succ_last,List.map_append,app,
      List.map_map,Function.comp_def,cast,List.map_cons, List.map_nil,
      List.sum_cons,List.sum_nil,Fin.val_last,Int.add_zero]
    by_cases h : k ≤ d
    · have rr := ih k h
      unfold sum tot at rr
      rw [rr,if_neg (by omega),Int.add_zero]
    · have he := ih d (by omega)
      have l := scongr (n := d) (f := fun t => if t.val < k then f (t.val+1) - f t.val else 0)
        (g := fun t => if t.val < d then f (t.val+1) - f t.val else 0) (by intro t; simp [t.isLt,show t.val < k by omega])
      have r := l.trans he
      unfold sum tot at r
      rw [r,if_pos (by omega),show k = d+1 by omega]; omega

namespace Ext
variable {W : Windows m d} (E : W.Ext)
theorem balance {i j : Job m d} (h : i ≠ j) : E.prev i j + E.prev j i = 1 := by
  have ht := E.total h
  have ha := E.asymm (x:=i) (y:=j)
  unfold prev; grind

theorem gm (i : Fin m) : sum d (fun t => E.prev (.inr t) (.inl i)) = (E.cut i : Int) := by
  have h := prefixSum (fun n => (n:Int)) (E.cut i) (E.cut_le i)
  simpa [prev, E.before,show ∀ t : Int, t+1-t = 1 by intro; omega] using h

theorem mg (i : Fin m) (f : Nat → Int) :
    sum d (fun t => (f (t.val+1) - f t.val) * E.prev (.inl i) (.inr t)) =
    f d - f (E.cut i) := by
  have h := prefixSum f (E.cut i) (E.cut_le i)
  have g := prefixSum f d (Nat.le_refl d)
  have e := scongr (n:=d) (f := fun t => (f (t.val+1) - f t.val) * E.prev (.inl i) (.inr t))
    (g := fun t => (if t.val < d then f (t.val+1) - f t.val else 0) -
      (if t.val < E.cut i then f (t.val+1) - f t.val else 0)) (by
        intro t; simp only [prev,E.after]; split <;> split <;> split <;> first | omega | simp <;> omega)
  rw [e, ssub, g, h]; omega

theorem gg (s t : Fin d) : E.prev (.inr s) (.inr t) = if s.val < t.val then 1 else 0 := by
  have hl : E.lt (.inr s) (.inr t) ↔ s.val < t.val := by
    constructor
    · intro h
      have h1 : ¬ t.val < s.val := fun ht => E.asymm h (E.extendsArc (by simp [arc,left,right];omega))
      have h2 : s.val ≠ t.val := by
        intro e; rw [Fin.ext e] at h; exact E.irrefl _ h
      omega
    · intro h; exact E.extendsArc (by simp [arc,left,right];omega)
  simp [prev,hl]
end Ext

variable (W : Windows m d) (u : Fin m → Int) (E : (W.scaled u).Ext)
noncomputable def mm (j i : Fin m) := W.price j * E.prev (.inl i) (.inl j)
def fixed : Int :=
  sum m (fun i => W.price i + W.pot u (d * W.scale u)) +
  sum (d * W.scale u) (fun t => W.signed u (.inr t) *
    (1 + sum (d * W.scale u) (fun s => if s.val < t.val then 1 else 0)))

theorem partitionCost :
    E.objective ones (W.signed u) =
    W.fixed u + sum m (fun i => W.raw u i (E.cut i)) + sum m (fun j => sum m (W.mm u E j)) := by
  unfold Ext.objective
  rw [jSum]
  have mobile (i : Fin m) :
      W.signed u (.inl i) * E.completion ones (.inl i) =
      W.price i + W.price i * E.cut i + sum m (W.mm u E i) := by
    unfold mm
    simp only [Ext.completion,ones,jSum,Int.mul_one, Ext.gm, signed,smul]
    grind
  have guard (t : Fin (d * W.scale u)) :
      W.signed u (.inr t) * E.completion ones (.inr t) =
      W.signed u (.inr t) * (1 + sum (d * W.scale u) (fun s => if s.val < t.val then 1 else 0)) +
      sum m (fun i => W.signed u (.inr t) * E.prev (.inl i) (.inr t)) := by
    simp only [Ext.completion,ones,jSum,Int.mul_one, Ext.gg,smul]
    grind
  rw [scongr mobile,scongr guard,sadd,sadd,sadd,
    sswap (fun t i => W.signed u (.inr t) * E.prev (.inl i) (.inr t))]
  have telescope (i : Fin m) :
      sum (d * W.scale u) (fun t => W.signed u (.inr t) * E.prev (.inl i) (.inr t)) =
      W.pot u (d * W.scale u) - W.pot u (E.cut i) := E.mg i (W.pot u)
  rw [scongr telescope]
  simp only [fixed,raw,sadd,ssub]
  omega
end Cap.Windows
