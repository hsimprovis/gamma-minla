import CapPartition
namespace Cap.Windows
open Classical
variable {m d : Nat} (W : Windows m d) (u : Fin m → Int) (E : (W.scaled u).Ext)
def basePair (j i : Fin m) : Int :=
  if W.a i < W.a j ∨ (W.a i = W.a j ∧ i.val < j.val) then W.price j else 0

theorem pairSum (i j : Fin m) :
    W.mm u E j i + W.mm u E i j =
      W.basePair j i + W.basePair i j + W.changePair u E i j + W.changePair u E j i := by
  by_cases h : i = j
  · subst j; simp [mm,Ext.prev,E.irrefl,basePair,changePair,move]
  have t := E.total (i := .inl i) (j := .inl j) (by simp [h])
  have a := E.asymm (x := .inl i) (y := .inl j)
  have b : W.a i = W.a j → W.price i = W.price j := by
    intro e; simp [price,e,(W.sep i j (.inl e)).2]
  have ne : i.val ≠ j.val := fun he => h (Fin.ext he)
  simp only [mm,Ext.prev,basePair,changePair,move,decide_eq_true_eq]
  grind

theorem mobileSum :
    sum m (fun i => sum m (W.mm u E i)) =
    sum m (fun i => sum m (W.basePair i)) + sum m (fun i => sum m (W.changePair u E i)) := by
  have h := scongr fun i => scongr fun j => W.pairSum u E i j
  simp only [sadd] at h
  have h₁ := sswap (W.mm u E)
  have h₂ := sswap W.basePair
  have h₃ := sswap (W.changePair u E)
  omega

def offset : Int :=
  W.fixed u + sum m (fun i => W.raw u i ((W.scaled u).a i)) + sum m (fun j => sum m (W.basePair j))
theorem cost_identity : E.objective ones (W.signed u) = W.offset u + W.difference u E := by
  rw [partitionCost,mobileSum]; simp only [offset,difference,extra,sadd,ssub]; omega

def target (b : Int) := W.offset u + b - W.energy u zero
theorem reduction (hu : ∀ i j, W.a i = W.a j → u i = u j) (b : Int) :
    (∃ z, W.energy u z ≤ b) ↔
    ∃ F : (W.scaled u).Ext, F.objective ones (W.signed u) ≤ W.target u b := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨(W.scaled u).endpoint z false, ?_⟩
    rw [W.cost_identity,W.realize u hu]; unfold target; omega
  · rintro ⟨F,hF⟩
    refine ⟨W.bits u F,?_⟩
    have := W.roundDown u F hu
    rw [W.cost_identity] at hF; unfold target at hF; omega
end Cap.Windows
