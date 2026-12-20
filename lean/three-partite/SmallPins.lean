import SmallData
import PinnedLayout

/-! Translate the two large crossing groups of each site to physical vertices. -/
namespace Gamma.Reduction.Small
open Layout Expand
variable {n : Nat}

theorem scaled_sum (A b t : Nat) (bs : List Block) (f : Transfer.Point → Nat) :
    let I := transfer A b t bs
    Transfer.total (fun i => f (pt I i)) (others I (t*total bs*512)) =
      t * (bs.map (fun v => v.count * f (point v))).sum := by
  intro I
  let K := t*total bs*512
  let tail := bs.map (fun p => {p with count := t*p.count})
  have heq : (others I K).map (pt I) = blocks tail := by
    unfold others
    rw [List.map_drop,pt_list]
    change (List.replicate K (Transfer.center A) ++ blocks tail).drop K = blocks tail
    simp
  rw [← tm _ f (pt I), heq, tb]
  change ((bs.map _).map _).sum = _
  simp only [List.map_map,Function.comp_def,point,Nat.mul_assoc]
  rw [← totalSum,Transfer.total_mul,totalSum]

private theorem contains (bs : List Block) (x : Block) (h : x ∈ bs) :
    x.count ≤ (bs.map (fun v => v.count * (if point v = point x then 1 else 0))).sum := by
  induction bs with
  | nil => simp at h
  | cons v bs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hm
    · simp
    · exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)

private theorem location (E : Edges) (v : Block) (hv : v ∈ points n E)
    (z : Nat) (he : indexOf (point v) = some z) :
    NearSite z (point v) ∧ ∃ i, i < n ∧ z = i*32 := by
  rcases List.mem_append.mp hv with hm|hm
  · obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
    have hn := List.mem_range.mp hi
    have hz : i * 32 + 2 ≤ v.q ∧ v.q ≤ i * 32 + 31 ∧
        i * 32 ≤ v.j ∧ v.j ≤ i * 32 + 65 := by
      simp only [core,site,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [node,U,L] <;> omega
    have : z = i*32 := by
      unfold indexOf at he
      dsimp only [point] at he
      split at he <;> simp at he <;> omega
    exact ⟨by simp only [NearSite, point]; omega, i, hn, this⟩
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hm
    simp only [indexOf,point,probe,node,L] at he
    split at he <;> simp at he <;> omega

theorem havePins (n A b t : Nat) (E : Edges) :
    let bs := points n E
    Pinned (transfer A b t bs) (t*total bs*512) (t*M n E) indexOf := by
  intro bs
  let I := transfer A b t bs
  let K := t*total bs*512
  have cnt (x : Block) (h : x ∈ bs) :
      t*x.count ≤ Transfer.total (fun j => if pt I j = point x then 1 else 0) (others I K) := by
    rw [scaled_sum A b t bs (fun p => if p = point x then 1 else 0)]
    exact Nat.mul_le_mul_left _ (contains bs x h)
  intro v hv z hz
  have hm : pt I v ∈ blocks (bs.map (fun p => {p with count := t*p.count})) := by
    have hh := List.mem_map_of_mem (f:=pt I) hv
    unfold others at hh
    rw [List.map_drop,pt_list] at hh
    change pt I v ∈ (List.replicate K (Transfer.center A) ++ blocks _).drop K at hh
    simpa using hh
  obtain ⟨u,hu,hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
  have he : pt I v = point w := (List.mem_replicate.mp hp).2
  rw [he] at hz ⊢
  obtain ⟨near,i,hi,rfl⟩ := location E w hw z hz
  let x := node n (i*L n+2) ((n-i)*L n+7) (M n E)
  let y := node n (i*L n+30) ((n-i)*L n+9) (M n E)
  have mem : ∀ u ∈ core n E i, u ∈ bs := fun u h => List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,h⟩)
  refine ⟨near, point x, point y, ?_, ?_, ?_, cnt x (mem x (by simp [x,core,site])),
    cnt y (mem y (by simp [y,core,site]))⟩
  all_goals simp only [NearSite, Transfer.inversion,point,x,y,node,U,L] <;> omega

end Gamma.Reduction.Small
