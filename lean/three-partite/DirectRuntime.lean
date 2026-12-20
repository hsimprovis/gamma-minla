import RuntimeBuild
import SmallComplete

/-!
# Counting the direct reduction

The input, list representation and tick convention are those of
`RuntimeBuild` and `RuntimeOutput`. The direct algorithm uses the same
scans, but the core count is L^5, the multiplier is L^2 and the transfer
adds no slack. Fixed powers up to five are charged as straight-line
multiplications. Divisions by two and four are shifts.
-/
namespace Gamma.Reduction.Small.Direct
open Runtime

def applyScale (A b D : Nat) (bs : List Block) : Instance × Nat :=
  let (t,c₁) := sumCounts bs
  let K := D*t*A
  let (scaled,c₂) := walk (fun p => ({p with count := D*p.count},7)) bs
  let all := Block.mk A A K :: scaled
  let (ac,c₃) := sumEval (fun x => ((x.q+x.j)*x.count,7)) all
  let (pc,c₄) := pairScan all
  let C := A^2+ac+(A^3-A^2)+K*(2*A^2-A)+pc
  (⟨A,all,C + D^2*b⟩,c₁+c₂+c₃+c₄+65)

theorem applyScale_val (A b D : Nat) (bs : List Block) :
    (applyScale A b D bs).1 = Small.transfer A b D bs := by
  simp [applyScale,sumCounts_spec,walk_val,sumVal,pairScan_val,Small.transfer]

theorem applyScale_cost (A b D : Nat) (bs : List Block) :
    (applyScale A b D bs).2 ≤ transferCharge bs.length := by
  let scaled := walk (fun p => ({p with count := D*p.count},7)) bs
  let all := Block.mk A A (D*total bs*A) :: scaled.1
  have h₂ : scaled.2 ≤ bs.length*14+2 :=
    walk_cost' _ _ 7 (fun _ _ => Nat.le_refl _)
  have hl : all.length = bs.length+1 := by simp [all,scaled,walk_val]
  have h₃ := sumCost (fun x => ((x.q+x.j)*x.count,7)) all 7 (fun _ => Nat.le_refl 7)
  have h₄ := pairScan_cost all
  rw [hl] at h₃ h₄
  unfold applyScale
  simp only [sumCounts_spec]
  change 6*bs.length+2+scaled.2+(sumEval _ all).2+(pairScan all).2+65 ≤ _
  unfold transferCharge
  change _ ≤ (bs.length+1)*13+2 at h₃
  omega

theorem scan_val (n : Nat) (E : Edges) (i : Nat) :
    (scanH (L n) E i).1 = h n E i := by simp [scanH,sumVal,h]

theorem core_val (n : Nat) (E : Edges) (i : Nat) :
    (buildCore (L n) (U n) (M n E) E i).1 = core n E i := by
  have he : U n - 2*L n - i*L n = (n-i)*L n := by
    simp [U,Nat.add_mul,Nat.sub_mul]
  simp [buildCore,he,scan_val,core,site,node]

def compileEdges (n k : Nat) (E : Edges) : Instance × Nat :=
  let L := 1000*(3+n)^3
  let U := (n+2)*L
  let (is,t₀) := indices n []
  let (h,t₁) := sumEval (scanH L E) is
  let M := L^5
  let (rows,t₂) := walk (buildCore L U M E) is
  let (bulk,t₃) := flattenRows rows
  let (probes,t₄) := walk (buildProbe n L U) E
  let (z,t₅) := chooseSum E
  let b := 3*M*(h+L*z)+M*L/4-k*(M*L/2)
  let (I,t₆) := applyScale (U+2) b (L^2) (bulk++probes)
  (I, t₀+t₁+t₂+t₃+t₄+t₅+t₆+40*n+100)

def compile (n k : Nat) (a : Array Bool) : Instance × Nat :=
  let (E,te) := getEdges n a
  let (I,ti) := compileEdges n k E
  (I,te+ti+4)

def reduceAndEmit (n k : Nat) (a : Array Bool) : (List (List Bool) × Nat) × Nat :=
  let (I,t) := compile n k a
  let (rows,u) := emit I
  (rows,t+u+4)

theorem compileEdges_val (n k : Nat) (E : Edges) :
    (compileEdges n k E).1 = Small.transfer (U n+2) (target n k E) (T n) (points n E) := by
  unfold compileEdges
  simp only [indices_spec,List.append_nil]
  change (applyScale (U n+2) _ _ _).1 = _
  rw [applyScale_val]
  change Small.transfer (U n+2) _ (T n)
    ((flattenRows (walk (buildCore (L n) (U n) (M n E) E) (List.range n)).1).1 ++
    (walk (buildProbe n (L n) (U n)) E).1) = _
  simp only [flattenVal,walk_val,core_val,points,List.flatMap_def]
  simp only [target,chooseSum,sumVal,buildProbe,H,scanH,L,M,U]
  rfl

theorem compile_val (n k : Nat) (a : Array Bool) :
    (compile n k a).1 = Small.reduction (cells n a) k := by
  simp [compile,compileEdges_val,getEdges_val,Small.reduction]

theorem reduceAndEmit_val (n k : Nat) (a : Array Bool) :
    let I := Small.reduction (cells n a) k
    (reduceAndEmit n k a).1 =
      ((List.finRange I.size).map (fun u => (List.finRange I.size).map (I.graph u)), I.threshold) := by
  simp only [reduceAndEmit,compile_val,emit_output]

private theorem five (xs : List α) (f : α → List Block)
    (h : ∀ x, (f x).length = 5) : (xs.flatMap f).length = 5*xs.length := by
  induction xs <;> simp_all [List.flatMap_cons,Nat.mul_add] <;> omega

def compileCharge (n e : Nat) :=
  (6*n+2) + (n*(hCharge e+6)+2) + (n*(hCharge e+107)+2) + (n*45+2) +
  (e*25+2) + (e*15+2) + transferCharge (5*n+e) + 40*n+100

theorem compileEdges_cost (n k : Nat) (E : Edges) :
    (compileEdges n k E).2 ≤ compileCharge n E.length := by
  let is := List.range n
  let l := L n
  let u := (n+2)*l
  let h := (sumEval (scanH l E) is).1
  let m := l^5
  let r := walk (buildCore l u m E) is
  let p := walk (buildProbe n l u) E
  let bulk := flattenRows r.1
  let b := 3*m*(h+l*(chooseSum E).1)+m*l/4-k*(m*l/2)
  have hi : is.length = n := List.length_range
  have hr : r.1.length = n := by simp [r,is,walk_val]
  have hp : p.1.length = E.length := by simp [p,walk_val]
  have rowL (row : List Block) (hm : row ∈ r.1) : row.length = 5 := by
    change row ∈ (walk _ is).1 at hm
    rw [walk_val] at hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    rfl
  have bl : bulk.1.length = 5*n := by
    simp only [bulk,r,flattenVal,walk_val,← List.flatMap_def]
    exact (five is _ (fun _ => rfl)).trans (congrArg (5*·) hi)
  have countH := sumCost (scanH l E) is (hCharge E.length) (scanH_cost l E)
  have cR : r.2 ≤ n*(hCharge E.length+107)+2 := by
    have hh := walk_cost' (buildCore l u m E) is (hCharge E.length+100)
      (fun i _ => Nat.add_le_add_right (scanH_cost l E i) 100)
    simpa [hi,Nat.add_assoc] using hh
  have cB := flattenCost r.1 5 (fun row hm => Nat.le_of_eq (rowL row hm))
  have cP := walk_cost' (buildProbe n l u) E 18 (fun _ _ => Nat.le_refl 18)
  have cC := sumCost (fun (i,j) => (choose2 (j-i),9)) E 9 (fun _ => Nat.le_refl 9)
  have cT := applyScale_cost (u+2) b (l^2) (bulk.1++p.1)
  rw [List.length_append,bl,hp] at cT
  rw [hi] at countH
  rw [hr] at cB
  change bulk.2 ≤ n*45+2 at cB
  change p.2 ≤ E.length*25+2 at cP
  change (chooseSum E).2 ≤ E.length*15+2 at cC
  unfold compileEdges
  simp only [indices_spec,List.append_nil]
  change 6*n+2+(sumEval (scanH l E) is).2+r.2+bulk.2+p.2+(chooseSum E).2+
    (applyScale (u+2) b (l^2) (bulk.1++p.1)).2+40*n+100 ≤ _
  unfold compileCharge
  omega

theorem compiled_blocks (g : Graph n) (k : Nat) :
    (Small.reduction g k).middles.length = 5*n + (pairs g).length + 1 := by
  change (Block.mk _ _ _ :: (((List.range n).flatMap (core n (pairs g)) ++
    (pairs g).map (probe n)).map _)).length = _
  simp [five (List.range n) (core n (pairs g)) (fun _ => rfl)]

private theorem compileMono (n a b : Nat) (h : a ≤ b) : compileCharge n a ≤ compileCharge n b := by
  have hs : 5*n+a+1 ≤ 5*n+b+1 := by omega
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hs) hs
  have hh : hCharge a ≤ hCharge b := by unfold hCharge; omega
  have h₁ := Nat.mul_le_mul_left n (Nat.add_le_add_right hh 6)
  have h₂ := Nat.mul_le_mul_left n (Nat.add_le_add_right hh 107)
  unfold compileCharge transferCharge pairCharge
  omega

private theorem outputMono (n b m c : Nat) (hn : n ≤ m) (hb : b ≤ c) :
    outputCharge n b ≤ outputCharge m c := by
  unfold outputCharge
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

def verticesCap (n : Nat) := cSize*(n+3)^26
def blocksCap (n : Nat) := 5*n+n*n+1

/-- Degree 52 including the uncompressed Boolean matrix. -/
def opBound (n : Nat) :=
  32*n*n+20*n+4+compileCharge n (n*n)+4 + outputCharge (verticesCap n) (blocksCap n)+4

theorem reduction_operations (n k : Nat) (a : Array Bool) :
    (reduceAndEmit n k a).2 ≤ opBound n := by
  let g := cells n a
  let I := Small.reduction g k
  let E := pairs g
  have he : E.length ≤ n*n := Size.edge_bound g
  have hb : I.middles.length ≤ blocksCap n := by
    rw [compiled_blocks]
    exact Nat.add_le_add_right (Nat.add_le_add_left he _) _
  have hh := Nat.le_trans (emit_cost I) (outputMono _ _ _ _ (polynomial_bound g k) hb)
  have hi := Nat.le_trans (compileEdges_cost n k E) (compileMono _ _ _ he)
  have hv : (getEdges n a).2 = 32*n*n+20*n+4 := rfl
  change (compile n k a).2 + (emit (compile n k a).1).2+4 ≤ opBound n
  rw [compile_val]
  have hco : (compile n k a).2 = 32*n*n+20*n+4 + (compileEdges n k E).2 + 4 := by
    simp only [compile,getEdges_val,hv,E,g]
  rw [hco]
  change 32*n*n+20*n+4+(compileEdges n k E).2+4+(emit I).2+4 ≤ opBound n
  dsimp only [opBound,verticesCap]
  omega

end Gamma.Reduction.Small.Direct
