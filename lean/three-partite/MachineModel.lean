import ScheduleOutput


/-! A first-order presentation of the direct reduction. The executable part uses
only naturals, booleans, pairs and lists. The comparison with the graph
construction below also covers short inputs and indices outside a block. -/
namespace Gamma.Reduction.Machine

def cells (n : Nat) (a : Array Bool) : Graph n :=
  fun u v => (a[u.val*n+v.val]?).getD false

namespace Model

abbrev Input := Nat × Nat × List Bool
abbrev Output := Nat × List (List Bool) × List (List Bool) × List Nat × Nat × Nat
abbrev Triple := Nat × Nat × Nat
abbrev Compressed := Nat × List Triple × Nat

def edges (n : Nat) (xs : List Bool) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (fun j =>
      decide (i < j) && (xs.drop (i*n+j)).headD false)).map fun j => (i,j)

def L (_n : Nat) := 32

def M (n : Nat) (_es : List (Nat × Nat)) := 16777216*(1+n)^3

def T (n : Nat) := 67108864*(1+n)

def rewardUnit (n : Nat) := n / 16 + 1

def U (n : Nat) := (n+2) * L n

def h (n : Nat) (es : List (Nat × Nat)) (i : Nat) :=
  16 * rewardUnit n + L n * (es.map (fun e => if decide (e.1 = i) then e.2-i else 0)).sum

def bonus (es : List (Nat × Nat)) (i : Nat) :=
  (es.map fun e =>
    if decide (e.1 = i) then 4*(e.2-e.1-1)+13
    else if decide (e.2 = i) then 5
    else if decide (e.1 < i) && decide (i < e.2) then 9 else 0).sum

def choose (n : Nat) := n * (n-1) / 2

def target (n k : Nat) (es : List (Nat × Nat)) :=
  let m := M n es
  let H := ((List.range n).map (h n es)).sum
  let G := ((List.range n).map (bonus es)).sum
  let Z := (es.map (fun e => 96*choose (e.2-e.1)+10*(e.2-e.1-1)+24)).sum
  let C := m*(5*H + 2*G + Z)
  C + m*(8*rewardUnit n) - k*(m*(16*rewardUnit n))

-- In a block, the three numbers are q, j and multiplicity.
def node (n x y c : Nat) : Triple := (x+1, U n+1-y, c)

def site (n : Nat) (es : List (Nat × Nat)) (i : Nat) : List Triple :=
  let m := M n es
  let add := fun x y => node n (i*L n+x) ((n-i)*L n+y)
  [add 2 7 m, add 4 11 (2*m), add 27 3 (2*m), add 30 9 m,
   add 25 0 (h n es i), add 25 2 (bonus es i)]

def points (n : Nat) (es : List (Nat × Nat)) : List Triple :=
  (List.range n).flatMap (fun i => site n es i) ++
    es.map (fun e => node n (e.2*L n+16) ((n-e.1)*L n+5) 1)

def mass (bs : List Triple) := (bs.map (fun b => b.2.2)).sum

def shared (b c : Triple) := min b.1 c.1 + min b.2.1 c.2.1

def contribution (bs : List Triple) (i : Nat) :=
  let b := (bs.drop i).headD (0,0,0)
  choose b.2.2 * shared b b +
    ((bs.drop (i+1)).map (fun c => b.2.2 * c.2.2 * shared b c)).sum

def pairSum (bs : List Triple) := ((List.range bs.length).map (contribution bs)).sum

def reserveTerm (A : Nat) (b : Triple) :=
  let t := 32 * (b.1 / 32)
  let r := b.1 - t
  b.2.2 * (if decide (r = 17) || decide (r = 26) then 0
    else (A*t + 2*t*(A-t) + t*t) - 1024*A)

def reserve (A : Nat) (bs : List Triple) := (bs.map (reserveTerm A)).sum

def transfer (A b t : Nat) (bs : List Triple) : Compressed :=
  let K := t * mass bs * 512
  let blocks := (A,A,K) :: bs.map (fun p => (p.1, p.2.1, t*p.2.2))
  let arcs := A^2 + (blocks.map (fun c => (c.1+c.2.1)*c.2.2)).sum
  let C := arcs + (A^3 - A^2) + K*(2*A^2-A) + pairSum blocks
  (A,blocks,C+t^2*b+t*reserve A bs)

def build (n k : Nat) (es : List (Nat × Nat)) :=
  transfer (2*(U n+2)) (target n k es) (T n) (points n es)

-- Vertices carry a rank (source, middle, sink) and up to two coordinates.
def middle (bs : List Triple) (i : Nat) : Triple :=
  let vs := bs.flatMap fun b => (List.range b.2.2).map fun _ => (1,b.1,b.2.1)
  (vs.drop i).headD (1,0,0)

def vertex (A : Nat) (bs : List Triple) (i : Nat) : Triple :=
  if decide (i < A) then (0,i+1,0)
  else if decide (i < 2*A) then (2,i-A+1,0)
  else middle bs (i-2*A)

def adjacent (u v : Triple) : Bool :=
  if decide (u.1 = 0) then
    decide (v.1 = 2) || (decide (v.1 = 1) && decide (u.2.1 ≤ v.2.1))
  else decide (u.1 = 1) && decide (v.1 = 2) && decide (v.2.1 ≤ u.2.2)

def arc (I : Compressed) (i j : Nat) : Bool :=
  adjacent (vertex I.1 I.2.1 i) (vertex I.1 I.2.1 j)

def emit (I : Compressed) : Output :=
  let n := 2*I.1 + mass I.2.1
  let us := List.range n
  let fwd := us.map fun i => us.map (arc I i)
  let rev := us.map fun i => us.map fun j => arc I j i
  let data := us.map fun i =>
    n + (us.filter (fun j => arc I j i)).length - (us.filter (arc I i)).length
  let c := I.2.2
  (n,fwd,rev,data,c,min c (n^3) + n^2*(n+1)/2)

def run (x : Input) : Output :=
  emit (build x.1 x.2.1 (edges x.1 x.2.2))

def pack (o : Binary.Outputs) : Output :=
  (o.size, o.forward, o.reverse, o.data, o.arrangement, o.schedule)

private def block (b : Block) : Triple := (b.q,b.j,b.count)

private def compress (I : Instance) : Compressed :=
  (I.A, I.middles.map block, I.threshold)

private def encode : Vertex → Triple
  | .source i => (0,i,0)
  | .middle q j => (1,q,j)
  | .sink i => (2,i,0)

private theorem range_eq (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem lookup {α : Type} (xs : List α) (i : Nat) (d : α) :
    (xs.drop i).headD d = xs[i]?.getD d := by
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]

theorem edges_eq (n : Nat) (a : Array Bool) : edges n a.toList = pairs (cells n a) := by
  simp only [edges, range_eq, List.flatMap_map, List.filter_map, List.map_map,
    Function.comp_def, lookup, Array.getElem?_toList, pairs, cells]

private theorem h_eq (n : Nat) (es : Edges) : h n es = Small.h n es := by
  funext i
  simp [h, Small.h, L, Small.L, rewardUnit, Small.half, Small.unit]

private theorem bonus_eq (n : Nat) (es : Edges) : bonus es = Small.bonus n es := by
  funext i
  simp [bonus, Small.bonus]
  rfl

private theorem target_eq (n k : Nat) (es : Edges) : target n k es = Small.target n k es := by
  simp only [target, h_eq, bonus_eq n, Small.target, Small.base, Small.H, Small.G]
  rfl

private theorem points_eq (n : Nat) (es : Edges) :
    points n es = (Small.points n es).map block := by
  simp only [points, Small.points, List.map_append, List.map_flatMap, List.map_map,
    site, h_eq, bonus_eq n, List.map_cons, List.map_nil, Small.core, Small.site]
  rfl

private theorem mass_eq (bs : List Block) : mass (bs.map block) = total bs := by
  simp only [mass, List.map_map]
  rfl

private theorem pairSum_cons (b : Triple) (bs : List Triple) :
    pairSum (b :: bs) = choose b.2.2 * shared b b +
      (bs.map (fun c => b.2.2 * c.2.2 * shared b c)).sum + pairSum bs := by
  simp only [pairSum, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.sum_cons, List.map_map, Function.comp_def, contribution, List.drop_zero,
    List.headD_cons, List.drop_succ_cons]
  rfl

private theorem pairSum_eq (bs : List Block) : pairSum (bs.map block) = pairConstant bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, pairSum_cons, ih, pairConstant, List.map_map]
    rfl

private theorem reserve_eq (A : Nat) (bs : List Block) :
    reserve A (bs.map block) = Small.reserve A bs := by
  unfold reserve Small.reserve
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, reserveTerm, block, Small.indexOf, point,
    Bool.or_eq_true, decide_eq_true_eq]
  split <;> rfl

private theorem transfer_eq (A b t : Nat) (bs : List Block) :
    transfer A b t (bs.map block) = compress (Small.transfer A b t bs) := by
  simp only [compress, Small.transfer, transfer, mass_eq, reserve_eq, List.map_cons, List.map_map,
    Function.comp_def]
  have hp := pairSum_eq (⟨A,A,t*total bs*512⟩ :: bs.map (fun p => {p with count := t*p.count}))
  simp only [List.map_cons, List.map_map, Function.comp_def, block] at hp
  simp only [block, hp]

private theorem build_eq (g : Graph n) (k : Nat) :
    build n k (pairs g) = compress (Small.reduction g k) := by
  rw [build, points_eq, target_eq, transfer_eq]
  rfl

private theorem middle_eq (bs : List Block) (i : Nat) :
    middle (bs.map block) i = encode (findMiddle bs i) := by
  induction bs generalizing i with
  | nil => simp [middle, findMiddle, encode]
  | cons b bs ih =>
    simp only [middle, lookup, List.map_cons, List.flatMap_cons, block, findMiddle] at ih ⊢
    split
    · next hi =>
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi),
        List.getElem_map]
      rfl
    · next hi =>
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),
        List.length_map, List.length_range]
      exact ih _

private theorem vertex_eq (I : Instance) (i : Fin I.size) :
    vertex I.A (I.middles.map block) i.val = encode (I.vertex i) := by
  simp only [vertex, decide_eq_true_eq, middle_eq, Instance.vertex]
  split
  · rfl
  · split <;> rfl

private theorem adjacent_eq (u v : Vertex) : adjacent (encode u) (encode v) = joins u v := by
  cases u <;> cases v <;> rfl

private theorem arc_eq (I : Instance) (i j : Fin I.size) :
    arc (compress I) i.val j.val = I.graph i j := by
  simp only [arc, compress, vertex_eq, adjacent_eq]
  rfl

private theorem emit_eq (I : Instance) : emit (compress I) = pack (Binary.expected I) := by
  have hn : 2*(compress I).1 + mass (compress I).2.1 = I.size := by
    simp only [compress, mass_eq, Instance.size]
  simp only [emit, hn, range_eq, List.map_map, List.filter_map, List.length_map,
    Function.comp_def, arc_eq, pack, Binary.expected, Binary.matrix, Schedule.bound,
    Schedule.offset_formula]
  rfl

theorem from_pairs_eq {n : Nat} (g : Graph n) (k : Nat) :
    emit (build n k (pairs g)) = pack (Binary.expected (Small.reduction g k)) := by
  rw [build_eq,emit_eq]

theorem run_eq (n k : Nat) (a : Array Bool) :
    run (n,k,a.toList) = pack (Binary.expected (Small.reduction (cells n a) k)) := by
  simp only [run, edges_eq, build_eq, emit_eq]

end Model
end Gamma.Reduction.Machine
