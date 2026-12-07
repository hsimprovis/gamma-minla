import RuntimeOutput

/-! Counted word-RAM loops for the construction of the compressed graph.
The input adjacency matrix is a flat random-access array in row-major order.
Out-of-range cells read as false. The intended input has exactly n² cells.
The bounds count control, memory and arithmetic operations including fixed
small powers. Multiplications are word operations in this accounting.
-/
namespace Gamma.Reduction.Runtime

def cells (n : Nat) (a : Array Bool) : Graph n :=
  fun u v => (a[u.val*n+v.val]?).getD false

def sumEval (f : α → Nat × Nat) : List α → Nat × Nat
  | [] => (0,2)
  | x :: xs =>
    let (u,a) := f x
    let (v,b) := sumEval f xs
    (u+v,a+b+6)

theorem sumVal (f : α → Nat × Nat) (xs : List α) :
    (sumEval f xs).1 = (xs.map (fun x => (f x).1)).sum := by
  induction xs <;> simp_all [sumEval]

theorem sumCost (f : α → Nat × Nat) (xs : List α) (c : Nat) (h : ∀ x, (f x).2 ≤ c) :
    (sumEval f xs).2 ≤ xs.length*(c+6)+2 := by
  induction xs with
  | nil => simp [sumEval]
  | cons i xs ih =>
    have := h i
    simp only [sumEval,List.length_cons,Nat.succ_mul]
    omega

/-- A bounded loop with a fixed-size pair test and two-word output nodes. -/
def edgeRow (g : Graph n) (i : Fin n) : List (Fin n) → Edges
  | [] => []
  | j::js =>
    let rest := edgeRow g i js
    if i.val < j.val && g i j then (i.val,j.val)::rest else rest

private theorem rowVal (g : Graph n) (i : Fin n) (js : List (Fin n)) :
    edgeRow g i js = (js.filter (fun j => i.val < j.val && g i j)).map
      (fun j => (i.val,j.val)) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [edgeRow, List.filter_cons]; split <;> simp [ih]

/-- Concatenate one outgoing list at a time. Copying that list is bounded
by n nodes. The finite range is shared across all rows (linear to build).
The constant 32 per inspected pair includes one RAM lookup, index
arithmetic, comparisons, branching, allocation, and concatenation.
-/
def getEdges (n : Nat) (a : Array Bool) : Edges × Nat :=
  let vs := List.finRange n
  (vs.flatMap (fun i => edgeRow (cells n a) i vs), 32*n*n+20*n+4)

theorem getEdges_val (n : Nat) (a : Array Bool) : (getEdges n a).1 = pairs (cells n a) := by
  simp [getEdges,pairs,rowVal]

def scanH (L : Nat) (E : Edges) (i : Nat) : Nat × Nat :=
  let (v,t) := sumEval (fun (a,j) => (if a = i then j-i else 0,6)) E
  (L/2+L*v,t+6)

def hCharge (e : Nat) := e*12+8

theorem scanH_val (n : Nat) (E : Edges) (i : Nat) :
    (scanH (Size.L n) E i).1 = Size.h n E i := by simp [scanH,sumVal,Size.h]

theorem scanH_cost (L : Nat) (E : Edges) (i : Nat) :
    (scanH L E i).2 ≤ hCharge E.length := by
  have h := sumCost (fun (x : Nat × Nat) => (if x.1=i then x.2-i else 0,6)) E 6
    (fun _ => Nat.le_refl 6)
  change _ + 6 ≤ _
  unfold hCharge
  exact Nat.add_le_add_right h 6

def buildCore (L U M : Nat) (E : Edges) (i : Nat) : List Block × Nat :=
  let (h,t) := scanH L E i
  let add := fun x y count => Block.mk (i*L+x+1) (U+1-y) count
  let aux := fun y => (U-2*L-i*L)+y
  ([add 2 (aux 6) M,add 4 (aux 10) (2*M),add 6 (aux 2) (2*M),
    add 8 (aux 8) M,add 5 (aux 0) h],t+100)

theorem buildCore_val (n : Nat) (E : Edges) (i : Nat) :
    (buildCore (Size.L n) (Size.U n) (Size.M n E) E i).1 = Size.core n E i := by
  have he : Size.U n - 2*Size.L n - i*Size.L n = (n-i)*Size.L n := by
    simp [Size.U,Nat.add_mul,Nat.sub_mul]
  simp [buildCore,he,scanH_val,Size.core,Size.node]

/-- Stable concatenation with charge for each emitted node. -/
def flattenRows : List (List α) → List α × Nat
  | [] => ([],2)
  | r::rs => let (v,t) := flattenRows rs; (r++v,8*r.length+t+5)

theorem flattenVal (rs : List (List α)) : (flattenRows rs).1 = rs.flatten := by
  induction rs <;> simp_all [flattenRows]

theorem flattenCost (rs : List (List α)) (k : Nat) (h : ∀ r ∈ rs, r.length ≤ k) :
    (flattenRows rs).2 ≤ rs.length*(8*k+5)+2 := by
  induction rs with
  | nil => simp [flattenRows]
  | cons r rs ih =>
    have hr := h r (by simp)
    have hh := ih (fun r hr => h r (by simp [hr]))
    simp only [flattenRows,List.length_cons,Nat.succ_mul rs.length]
    omega

def buildProbe (n L U : Nat) (e : Nat × Nat) : Block × Nat :=
  (⟨e.2*L+6,U+1-((n-e.1)*L+4),1⟩,18)

def chooseSum (E : Edges) := sumEval (fun (i,j) => (choose2 (j-i),9)) E

def pairScan : List Block → Nat × Nat
  | [] => (0,2)
  | b :: bs =>
    let (tail,t₁) := pairScan bs
    let (v,t₂) := sumEval (fun c => (b.count*c.count*common b c,14)) bs
    (choose2 b.count*common b b + v + tail,t₁+t₂+22)

theorem pairScan_val (bs : List Block) : (pairScan bs).1 = pairConstant bs := by
  induction bs <;> simp_all [pairScan,pairConstant,sumVal]

def pairCharge (b : Nat) := 20*b*b+25*b+2

theorem pairScan_cost (bs : List Block) : (pairScan bs).2 ≤ pairCharge bs.length := by
  induction bs with
  | nil => simp [pairScan,pairCharge]
  | cons b bs ih =>
    have h := sumCost (fun c => (b.count*c.count*common b c,14)) bs 14 (fun _ => Nat.le_refl 14)
    simp only [pairScan,List.length_cons,pairCharge,Nat.mul_add,Nat.add_mul,Nat.mul_one] at ih ⊢
    change _ ≤ bs.length*20+2 at h
    omega

def transferRun (A b : Nat) (bs : List Block) : Instance × Nat :=
  let (t,c₁) := sumCounts bs
  let D := 5*t*A^2+1
  let m := D*t
  let K := m*A
  let (scaled,c₂) := walk (fun p => ({p with count := D*p.count},7)) bs
  let all := Block.mk A A K :: scaled
  let (ac,c₃) := sumEval (fun x => ((x.q+x.j)*x.count,7)) all
  let (pc,c₄) := pairScan all
  let C := A^2+ac+(A^3-A^2)+K*(2*A^2-A)+pc
  (⟨A,all,C + D^2*b+5*m*A^2⟩,c₁+c₂+c₃+c₄+65)

theorem transferRun_val (A b : Nat) (bs : List Block) :
    (transferRun A b bs).1 = transfer A b bs := by
  simp [transferRun,sumCounts_spec,walk_val,sumVal,pairScan_val,transfer]

def transferCharge (b : Nat) :=
  (6*b+2) + (b*14+2) + ((b+1)*13+2) + pairCharge (b+1) + 65

theorem transferRun_cost (A b : Nat) (bs : List Block) :
    (transferRun A b bs).2 ≤ transferCharge bs.length := by
  let d := 5*total bs*A^2+1
  let scaled := walk (fun p => ({p with count := d*p.count},7)) bs
  let all := Block.mk A A (d*total bs*A) :: scaled.1
  have h₂ : scaled.2 ≤ bs.length*14+2 :=
    walk_cost' _ _ 7 (fun _ _ => Nat.le_refl _)
  have hl : all.length = bs.length+1 := by simp [all,scaled,walk_val]
  have h₃ := sumCost (fun x => ((x.q+x.j)*x.count,7)) all 7 (fun _ => Nat.le_refl 7)
  have h₄ := pairScan_cost all
  rw [hl] at h₃ h₄
  unfold transferRun
  simp only [sumCounts_spec]
  change 6*bs.length+2+scaled.2+(sumEval _ all).2+(pairScan all).2+65 ≤ _
  unfold transferCharge
  change _ ≤ (bs.length+1)*13+2 at h₃
  omega

end Gamma.Reduction.Runtime
