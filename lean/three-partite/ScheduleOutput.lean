import SmallSchedules
import RuntimeOutput

/-! Convert the actual list of matrix rows to the two single-machine inputs.
A row pass takes a head and a tail per row. Each count scans a bit list once.
The number of columns is also the number of rows, computed by the first scan.
No random access to a linked list or oracle for degrees is used. -/
namespace Gamma.Reduction.Binary
open Schedule

abbrev Rows := List (List Bool)

def matrix {n : Nat} (g : Graph n) : Rows :=
  (List.finRange n).map fun u => (List.finRange n).map (g u)

def transpose : Nat → Rows → Rows × Nat
  | 0, _ => ([], 2)
  | m+1, rs =>
    let (tail, t) := transpose m (rs.map List.tail)
    ((rs.map (fun r => r.headD false)) :: tail, t + 20*rs.length + 8)

private theorem transpose_map {α : Type} (xs ys : List α) (f : α → α → Bool) :
    transpose ys.length (xs.map (fun x => ys.map (f x))) =
      (ys.map (fun y => xs.map (fun x => f x y)), ys.length * (20*xs.length+8) + 2) := by
  induction ys with
  | nil => simp [transpose]
  | cons y ys ih =>
    simp only [List.length_cons, transpose, List.map_map, Function.comp_def, List.map_cons,
      List.tail_cons, List.headD_cons, List.length_map, ih, Nat.succ_mul]
    congr 1
    omega

def countRow : List Bool → Nat × Nat
  | [] => (0, 2)
  | b :: bs =>
    let (v,t) := countRow bs
    ((if b then 1 else 0) + v, t+6)

private theorem count_map {α : Type} (xs : List α) (f : α → Bool) :
    countRow (xs.map f) = ((xs.filter f).length, xs.length*6+2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [countRow, ih, h, Nat.succ_mul] <;> omega

def loads (n : Nat) : Rows → Rows → List Nat × Nat
  | r::rs, c::cs =>
    let (outD,t) := countRow r
    let (inD,u) := countRow c
    let (tail,v) := loads n rs cs
    ((n+inD-outD) :: tail, t+u+v+12)
  | _, _ => ([],2)

private theorem loads_map {n : Nat} (g : Graph n) (xs : List (Fin n)) :
    loads n (xs.map (fun x => (List.finRange n).map (g x)))
        (xs.map (fun x => (List.finRange n).map (fun y => g y x))) =
      (xs.map (load g), xs.length * (12*n+16) + 2) := by
  induction xs with
  | nil => simp [loads]
  | cons x xs ih =>
    simp only [List.map_cons, loads, count_map, ih, List.length_finRange, List.length_cons,
      Nat.succ_mul, load, indegree, outdegree]
    congr 1
    omega

/-- The all-ones vector is implicit in the choice of scheduling objective. -/
structure Outputs where
  size : Nat
  forward : Rows
  reverse : Rows
  data : List Nat
  arrangement : Nat
  schedule : Nat

def convert (rs : Rows) (c : Nat) : Outputs × Nat :=
  let n := rs.length
  let (cs,t) := transpose n rs
  let (ds,u) := loads n rs cs
  let b := min c (n^3) + n^2*(n+1)/2
  (⟨n,rs,cs,ds,c,b⟩, t+u+6*n+48)

def extra (n : Nat) := (n*(20*n+8)+2) + (n*(12*n+16)+2) + 6*n + 48

def expected (I : Instance) : Outputs :=
  ⟨I.size, matrix I.graph, matrix (Dim.dual I.graph),
   (List.finRange I.size).map (load I.graph), I.threshold, bound I⟩

theorem convert_matrix (I : Instance) :
    convert (matrix I.graph) I.threshold = (expected I, extra I.size) := by
  have tr := transpose_map (List.finRange I.size) (List.finRange I.size) I.graph
  rw [List.length_finRange] at tr
  unfold convert matrix expected extra bound
  simp only [List.length_map, List.length_finRange, tr, loads_map, offset_formula]
  rfl

/-- All partial degree counts are bounded by the length of their row.
The largest products include the shift numerator before division. -/
def extraPeak (n : Nat) := 2*n + n^3 + n^2*(n+1) + 48

theorem convert_peak {n : Nat} (g : Graph n) (v : Fin n) :
    indegree g v ≤ n ∧ outdegree g v ≤ n ∧ n + indegree g v ≤ extraPeak n ∧
    load g v ≤ extraPeak n ∧ n^3 ≤ extraPeak n ∧ n^2*(n+1) ≤ extraPeak n ∧
    ∀ c, min c (n^3) + n^2*(n+1)/2 ≤ extraPeak n := by
  have hi : indegree g v ≤ n := by
    simpa [indegree] using List.length_filter_le (fun u => g u v) (List.finRange n)
  have ho : outdegree g v ≤ n := by
    simpa [outdegree] using List.length_filter_le (g v) (List.finRange n)
  unfold extraPeak load
  refine ⟨hi, ho, by omega, by omega, by omega, by omega, fun c => ?_⟩
  omega

end Gamma.Reduction.Binary
