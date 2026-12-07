import LayoutFrames
import Expansion
namespace Gamma.Reduction.Layout
open Transfer Expand
local notation "T" => Transfer.total
local notation "P" => Transfer.pairs

variable {I : Instance} {p : Order I.size}

theorem pos_injective {n : Nat} {q : Order n} {u v : Fin n} (hu : u ∈ q) (hv : v ∈ q)
    (he : pos q u = pos q v) : u = v := by
  induction q with
  | nil => simp at hu
  | cons a q ih =>
    by_cases h : a = u <;> by_cases k : a = v
    · exact h.symm.trans k
    · simpa [pos,List.idxOf_cons,cond_eq_if,h] using he
    · exact (show v = u by simpa [pos,List.idxOf_cons,cond_eq_if,k] using he).symm
    · apply ih ((List.mem_cons.mp hu).resolve_left (Ne.symm h))
        ((List.mem_cons.mp hv).resolve_left (Ne.symm k))
      simpa [pos,List.idxOf_cons,cond_eq_if,h,k] using he

def rank (I : Instance) (p : Order I.size) (i : MiddleIndex I) := pos p (mid I i)

theorem rank_inj (hp : Feasible I.graph p) {i j : MiddleIndex I} (he : rank I p i = rank I p j) :
    i = j := by
  have h := pos_injective (hp.1.mem_iff.mpr (mem_vertices (mid I i)))
    (hp.1.mem_iff.mpr (mem_vertices (mid I j))) he
  have h' := congrArg Fin.val h
  simp only [mid, Nat.add_left_cancel_iff] at h'
  exact Fin.ext h'

def allIds (I : Instance) := List.finRange (Reduction.total I.middles)
def specials (I : Instance) (K : Nat) := (allIds I).take K
def others (I : Instance) (K : Nat) := (allIds I).drop K
def sortedIds (I : Instance) (p : Order I.size) := orderBy (rank I p)

theorem sorted_strict (hp : Feasible I.graph p) :
    (sortedIds I p).Pairwise (fun i j => rank I p i < rank I p j) := by
  have h : (sortedIds I p).Pairwise (fun i j => rank I p i ≤ rank I p j) := by
    have hs := List.sorted_mergeSort (le:=fun x y => decide (rank I p x ≤ rank I p y))
      (fun _ _ _ hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc))) (fun a b => by simp; omega) (allIds I)
    simpa only [decide_eq_true_eq] using hs
  have hd : (sortedIds I p).Nodup := (orderBy_perm _).nodup_iff.mpr (nodup_vertices _)
  have both := List.pairwise_and_iff.mpr (And.intro h hd)
  exact both.imp (fun {i j} ⟨hle,hne⟩ =>
    Nat.lt_of_le_of_ne hle (fun he => hne (rank_inj hp he)))

def phys (hp : Feasible I.graph p) (s : Sides I) (i j : MiddleIndex I) :=
  let a := entry I p s i
  let b := entry I p s j
  if rank I p i < rank I p j then actual (frame hp) a b else actual (frame hp) b a

theorem phys_sym (hp : Feasible I.graph p) (s : Sides I) (i j : MiddleIndex I) :
    phys hp s i j = phys hp s j i := by
  unfold phys
  by_cases he : i = j
  · subst j; rfl
  · have hr : rank I p i ≠ rank I p j := fun h => he (rank_inj hp h)
    split <;> split <;> (first | rfl | omega)

theorem phys_sum (hp : Feasible I.graph p) (s : Sides I) :
    P (actual (frame hp)) ((sortedIds I p).map (entry I p s)) =
      P (phys hp s) (allIds I) := by
  rw [pm]
  calc
    _ = P (phys hp s) (sortedIds I p) := by
      apply pairs_congr
      exact (sorted_strict hp).imp (fun h => by simp [phys,h])
    _ = _ := pp (orderBy_perm _) _ (phys_sym hp s)

abbrev classified (I : Instance) (K : Nat) :=
  (∀ i : MiddleIndex I, i.val < K → pt I i = center I.A) ∧
  (∀ i : MiddleIndex I, K ≤ i.val → ordinary I.A (pt I i))

theorem good_of_classified {K : Nat} (hc : classified I K) : Good I := by
  intro i
  by_cases hi : i.val < K
  · exact .inl (hc.1 i hi)
  · exact .inr (hc.2 i (by omega))

theorem mem_special {i : MiddleIndex I} {K : Nat} (h : i ∈ specials I K) : i.val < K := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp h
  have e := congrArg Fin.val he
  simp only [specials,allIds,List.getElem_take,List.getElem_finRange,Fin.cast] at e
  simp only [specials,allIds,List.length_take,List.length_finRange] at hj
  omega

theorem mem_other {i : MiddleIndex I} {K : Nat} (h : i ∈ others I K) : K ≤ i.val := by
  obtain ⟨j,_,he⟩ := List.mem_iff_getElem.mp h
  have e := congrArg Fin.val he
  simp only [others,allIds,List.getElem_drop,List.getElem_finRange,Fin.cast] at e
  omega

def sharedID (I : Instance) (i j : MiddleIndex I) := shared (pt I i) (pt I j)
def penID (I : Instance) (s : Sides I) (i j : MiddleIndex I) := penalty (pt I i) (pt I j) (s i) (s j)
def energyID (I : Instance) (K : Nat) (s : Sides I) := P (penID I s) (others I K)

theorem energyID_eq (I : Instance) (K : Nat) (s : Sides I) :
    energyID I K s = P pe (((allIds I).map (fun i => (pt I i,s i))).drop K) := by
  rw [← List.map_drop, pm]
  rfl

theorem shared_sym (I : Instance) (i j : MiddleIndex I) : sharedID I i j = sharedID I j i := by
  simp [sharedID,shared,Nat.min_comm]

theorem central_pair (hp : Feasible I.graph p) (hg : Good I) (s : Sides I) (i j : MiddleIndex I)
    (hi : pt I i = center I.A) (hj : pt I j = center I.A) :
    phys hp s i j = sharedID I i j := by
  have hc (k : MiddleIndex I) (h : pt I k = center I.A) :
      before (frame hp) (rank I p k) I.A = I.A ∧ after (frame hp) (rank I p k) I.A = I.A := by
    have hl := mid_legal hp k (qBound hg k) (jBound hg k)
    rw [h] at hl
    exact ⟨count_all hl.1,count_all hl.2⟩
  obtain ⟨hi₁,hi₂⟩ := hc i hi
  obtain ⟨hj₁,hj₂⟩ := hc j hj
  simp only [phys,actual,entry,sharedID,pairCount,hi,hj,shared,center,Nat.min_self]
  unfold rank at *
  split <;> omega

theorem center_mix (hp : Feasible I.graph p) (s : Sides I) (z i : MiddleIndex I)
    (hz : pt I z = center I.A) :
    phys hp s z i = withCenter (frame hp) (entry I p s i) (rank I p z) := by
  rw [phys_sym]
  simp only [phys,withCenter,actual,entry,rank,hz,frame]

end Gamma.Reduction.Layout
