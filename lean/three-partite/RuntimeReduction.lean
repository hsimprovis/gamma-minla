import RuntimeBuild
namespace Gamma.Reduction.Runtime

def compileEdges (n k : Nat) (E : Edges) : Instance × Nat :=
  let e := E.length
  let L := Size.L n
  let U := (n+2)*L
  let (is,t₀) := indices n []
  let (h,t₁) := sumEval (scanH L E) is
  let P := h+e
  let M := 100*(U+1)*(P+1)^2*(n+1)
  let (rows,t₂) := walk (buildCore L U M E) is
  let (bulk,t₃) := flattenRows rows
  let (probes,t₄) := walk (buildProbe n L U) E
  let (z,t₅) := chooseSum E
  let b := 3*M*(h+L*z)+M*L/4-k*(M*L/2)
  let (I,t₆) := transferRun (U+2) b (bulk++probes)
  (I, t₀+t₁+t₂+t₃+t₄+t₅+t₆+4*e+40*n+100)

def compile (n k : Nat) (a : Array Bool) : Instance × Nat :=
  let (E,te) := getEdges n a
  let (I,ti) := compileEdges n k E
  (I,te+ti+4)

def reduceAndEmit (n k : Nat) (a : Array Bool) : (List (List Bool) × Nat) × Nat :=
  let (I,t) := compile n k a
  let (rows,u) := emit I
  (rows,t+u+4)

theorem compileEdges_val (n k : Nat) (E : Edges) :
    (compileEdges n k E).1 = reduceEdges n k E := by
  have hH : (sumEval (scanH (Size.L n) E) (List.range n)).1 = Size.H n E := by
    simp [sumVal,Size.H,scanH_val]
  unfold compileEdges
  simp only [indices_spec,List.append_nil,hH]
  change (transferRun (Size.U n+2) _ _).1 = _
  rw [transferRun_val]
  change transfer (Size.U n+2) _
    ((flattenRows (walk (buildCore (Size.L n) (Size.U n) (Size.M n E) E) (List.range n)).1).1 ++
    (walk (buildProbe n (Size.L n) (Size.U n)) E).1) = _
  simp only [flattenVal,walk_val,buildCore_val]
  simp only [List.flatMap_def,reduceEdges,chooseSum,sumVal,Size.core,Size.node,Size.M,Size.P,
    Size.H,Size.h,Size.L,Size.U,buildProbe]
  rfl

theorem compile_val (n k : Nat) (a : Array Bool) :
    (compile n k a).1 = reduction (cells n a) k := by
  simp [compile,compileEdges_val,getEdges_val,reduction]

theorem reduceAndEmit_val (n k : Nat) (a : Array Bool) :
    let I := reduction (cells n a) k
    (reduceAndEmit n k a).1 =
      ((List.finRange I.size).map (fun u => (List.finRange I.size).map (I.graph u)), I.threshold) := by
  simp only [reduceAndEmit,compile_val,emit_output]

def compileCharge (n e : Nat) :=
  (6*n+2) + (n*(hCharge e+6)+2) + (n*(hCharge e+107)+2) + (n*45+2) +
  (e*25+2) + (e*15+2) + transferCharge (5*n+e) + 4*e+40*n+100

theorem compileEdges_cost (n k : Nat) (E : Edges) :
    (compileEdges n k E).2 ≤ compileCharge n E.length := by
  let is := List.range n
  let L := Size.L n
  let U := (n+2)*L
  let h := (sumEval (scanH L E) is).1
  let M := 100*(U+1)*(h+E.length+1)^2*(n+1)
  let r := walk (buildCore L U M E) is
  let p := walk (buildProbe n L U) E
  let bulk := flattenRows r.1
  let b := 3*M*(h+L*(chooseSum E).1)+M*L/4-k*(M*L/2)
  have hi : is.length = n := List.length_range
  have hr : r.1.length = n := by simp [r,is,walk_val]
  have hp : p.1.length = E.length := by simp [p,walk_val]
  have rowL (row : List Block) (hm : row ∈ r.1) : row.length = 5 := by
    change row ∈ (walk _ is).1 at hm
    rw [walk_val] at hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    rfl
  have bl : bulk.1.length = 5*n := by
    change (flattenRows r.1).1.length = _
    rw [flattenVal,List.length_flatten,← hr,Nat.mul_comm]
    generalize he : r.1 = rs at *
    induction rs with
    | nil => simp
    | cons x xs ih =>
      have hc := rowL x (by simp)
      have gen : ∀ ys : List (List Block), (∀ y ∈ ys, y.length=5) →
          (ys.map List.length).sum = ys.length*5 := by
        intro ys
        induction ys with
        | nil => simp
        | cons z ys ih =>
          intro hh
          have hz := hh z (by simp)
          have ht := ih (fun y hy => hh y (by simp [hy]))
          simp [ht,hz,Nat.add_mul]
          omega
      exact gen _ rowL
  have countH := sumCost (scanH L E) is (hCharge E.length) (scanH_cost L E)
  have cR : r.2 ≤ n*(hCharge E.length+107)+2 := by
    have hh := walk_cost' (buildCore L U M E) is (hCharge E.length+100)
      (fun i _ => Nat.add_le_add_right (scanH_cost L E i) 100)
    simpa [hi,Nat.add_assoc] using hh
  have cB := flattenCost r.1 5 (fun row hm => Nat.le_of_eq (rowL row hm))
  have cP := walk_cost' (buildProbe n L U) E 18 (fun _ _ => Nat.le_refl 18)
  have cC := sumCost (fun (i,j) => (choose2 (j-i),9)) E 9 (fun _ => Nat.le_refl 9)
  have cT := transferRun_cost (U+2) b (bulk.1++p.1)
  rw [List.length_append,bl,hp] at cT
  rw [hi] at countH
  rw [hr] at cB
  change bulk.2 ≤ n*45+2 at cB
  change p.2 ≤ E.length*25+2 at cP
  change (chooseSum E).2 ≤ E.length*15+2 at cC
  unfold compileEdges
  simp only [indices_spec,List.append_nil]
  change 6*n+2+(sumEval (scanH L E) is).2+r.2+bulk.2+p.2+(chooseSum E).2+
    (transferRun (U+2) b (bulk.1++p.1)).2+4*E.length+40*n+100 ≤ _
  unfold compileCharge
  omega

end Gamma.Reduction.Runtime
