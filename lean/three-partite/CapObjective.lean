import CapJobs

/-! Two objective transformations for arbitrary linear extensions. -/
namespace Cap.Windows
variable {m d : Nat} {W : Windows m d}

def triangleSum (m d : Nat) : Int := ((m:Int)+d)*(m+d+1)/2

theorem jPlus (f g : Job m d → Int) :
    jSum (fun j => f j + g j) = jSum f + jSum g := by
  simp only [jSum,sadd]; omega

private theorem jMinus (f g : Job m d → Int) :
    jSum (fun j => f j - g j) = jSum f - jSum g := by
  simp only [jSum,ssub]; omega

theorem jScale (k : Int) (f : Job m d → Int) :
    jSum (fun j => k * f j) = k * jSum f := by
  simp only [jSum,smul,Int.mul_add]

private theorem jConstant (k : Int) :
    jSum (fun _ : Job m d => k) = ((m:Int)+d)*k := by
  simp only [jSum,sconst,Int.add_mul]

private theorem jTranspose (F : Job m d → Job m d → Int) :
    jSum (fun i => jSum (F i)) = jSum (fun j => jSum (fun i => F i j)) := by
  simp only [jSum,sadd]
  rw [sswap (fun i j => F (.inl i) (.inl j)),
      sswap (fun i j => F (.inl i) (.inr j)),
      sswap (fun i j => F (.inr i) (.inl j)),
      sswap (fun i j => F (.inr i) (.inr j))]
  omega

private theorem diagFin (i : Fin m) :
    sum m (fun j => if i = j then (1 : Int) else 0) = 1 := by
  have hl : (List.finRange m).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro r s hr hs hlt he
    have hv := congrArg Fin.val he
    simp only [List.getElem_finRange, Fin.cast] at hv
    omega
  have hi : i ∈ List.finRange m := List.mem_ofFn.mpr ⟨i,rfl⟩
  unfold sum tot
  generalize List.finRange m = l at hl hi ⊢
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hi with rfl | hm
    · have hz : tot l (fun j => if i = j then (1:Int) else 0) = tot l (fun _ => 0) :=
        tcongr fun j hj => if_neg (by rintro rfl; contradiction)
      rw [tconst,Int.mul_zero] at hz
      rw [List.map_cons,List.sum_cons,if_pos rfl]
      unfold tot at hz
      rw [hz,Int.add_zero]
    · rw [List.map_cons,List.sum_cons,if_neg (by rintro rfl; contradiction),
        Int.zero_add,ih hd hm]

theorem diagJob (i : Job m d) :
    jSum (fun j => if i = j then (1:Int) else 0) = 1 := by
  cases i <;> simp [jSum,diagFin,sconst]

namespace Ext
variable (E : W.Ext)

private theorem prev_total (i j : Job m d) :
    E.prev i j + E.prev j i = 1 - (if i = j then 1 else 0) := by
  by_cases h : i = j
  · subst j; simp [prev,E.irrefl]
  rcases E.total h with hlt|hgt
  · have hn : ¬ E.lt j i := fun hf => E.irrefl i (E.trans hlt hf)
    simp [prev,h,hlt,hn]
  · have hn : ¬ E.lt i j := fun hf => E.irrefl i (E.trans hf hgt)
    simp [prev,h,hgt,hn]

/-- For every job, the two positions counting from opposite ends sum
to the number of jobs plus one. -/
theorem dual_objective (w : Job m d → Int) :
    E.objective ones w + E.objective w ones = ((m:Int)+d+1)*jSum w := by
  have rev : E.objective w ones =
      jSum (fun i => w i + w i * jSum (fun j => E.prev i j)) := by
    simp only [objective,ones,completion,Int.one_mul,jPlus]
    rw [jTranspose (fun j i => E.prev i j * w i)]
    simp only [Int.mul_comm (E.prev _ _), jScale]
  rw [rev, objective, ← jPlus, ← jScale]
  apply congrArg jSum
  funext i
  have h : jSum (fun j => E.prev j i) + jSum (fun j => E.prev i j) = ((m:Int)+d)-1 := by
    rw [Int.add_comm,← jPlus]
    simp only [prev_total,jMinus,jConstant,diagJob,Int.mul_one]
  simp only [completion,ones,Int.mul_one]
  rw [show ((m:Int)+d+1) = 1+1+(jSum (fun j => E.prev j i) + jSum (fun j => E.prev i j)) by omega,
    Int.mul_comm _ (w i)]
  simp only [Int.mul_add,Int.mul_one]
  omega

theorem unit_objective : E.objective ones ones = triangleSum m d := by
  have h := E.dual_objective ones
  rw [show jSum (ones (m:=m) (d:=d)) = (m:Int)+d by unfold ones; rw [jConstant,Int.mul_one],Int.mul_comm] at h
  unfold triangleSum
  omega

theorem shift (w : Job m d → Int) (K : Int) :
    E.objective ones (fun j => w j + K) = E.objective ones w + K * triangleSum m d := by
  rw [← E.unit_objective]
  simp only [objective,Int.add_mul,jPlus,jScale,ones,Int.one_mul]

theorem unweighted (w : Job m d → Int) (K : Int) :
    E.objective (fun j => K - w j) ones =
      E.objective ones w + K * triangleSum m d - ((m:Int)+d+1)*jSum w := by
  have he (j : Job m d) :
      E.completion (fun i => K - w i) j = K * E.completion ones j - E.completion w j := by
    simp only [completion,ones,Int.mul_one,Int.mul_sub,jMinus,
      Int.mul_comm (E.prev _ _) K, jScale, Int.mul_add]
    omega
  have hr : E.objective (fun j => K - w j) ones = K * E.objective ones ones - E.objective w ones := by
    simp only [objective,ones,Int.one_mul,he,jMinus,jScale]
  rw [hr, E.unit_objective,← E.dual_objective]
  omega

end Ext
end Cap.Windows
