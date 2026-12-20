import SpacedSource
import MachineEmit

/-! Spacing the input edges in the executable reduction. -/
namespace Gamma.Reduction.Machine

namespace Model

def expandEdge (s : Nat) (es : Edges) (r : Nat) : Edges :=
  let e := (es.drop r).headD (0,0)
  let x := 2*s+r
  let y := 4*s+r
  [(e.1,x),(x,y),(e.2,y)]

def expandPaths (s : Nat) (es : Edges) :=
  (List.range es.length).flatMap (expandEdge s es)

def rowOrder (N : Nat) (es : Edges) : Edges :=
  (List.range N).flatMap fun i =>
    ((List.range N).filter (fun j =>
      decide (i < j) && decide ((i,j) ∈ es))).map fun j => (i,j)

def prepare (z : Input) : Program.Env :=
  let es := edges z.1 z.2.2
  let s := z.1 + es.length
  (5*s, z.2.1 + 4*s, rowOrder (5*s) (expandPaths s es))

private theorem range_nat (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem expand_eq {n : Nat} (g : Graph n) :
    expandPaths (Spaced.s g) (pairs g) = Spaced.paths g := by
  rw [expandPaths, range_nat, List.flatMap_map, Spaced.paths]
  apply congrArg (fun f => (List.finRange (pairs g).length).flatMap f)
  funext e
  have he : ((pairs g).drop e.val).headD (0,0) = (pairs g).get e := by
    rw [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero,
      List.getElem?_eq_getElem e.isLt]
    rfl
  simp only [expandEdge,he,Spaced.path,Spaced.u,Spaced.v,Spaced.x,Spaced.y]

private theorem rowOrder_eq {n : Nat} (g : Graph n) :
    rowOrder (Spaced.N g) (Spaced.paths g) = pairs (Spaced.graph g) := by
  simp only [rowOrder, range_nat, List.flatMap_map, List.filter_map, List.map_map,
    Function.comp_def, pairs, Spaced.graph]

theorem prepare_eq (n k : Nat) (a : Array Bool) :
    prepare (n,k,a.toList) = (Spaced.N (cells n a),Spaced.target (cells n a) k,
      pairs (Spaced.graph (cells n a))) := by
  simp only [prepare,edges_eq]
  change (Spaced.N (cells n a),Spaced.target (cells n a) k,
    rowOrder (Spaced.N (cells n a)) (expandPaths (Spaced.s (cells n a)) (pairs (cells n a)))) = _
  rw [expand_eq,rowOrder_eq]

end Model

namespace Program
open Fast

def expandEdge : Fast (fun z : (Nat × Edges) × Nat =>
    Model.expandEdge z.1.1 z.1.2 z.2) :=
  let e := headD.comp (pair (dropN.comp (pair snd (snd.comp fst))) (const (0,0)))
  let s := fst.comp fst
  let x := plus.comp (pair (times.comp (pair (const 2) s)) snd)
  let y := plus.comp (pair (times.comp (pair (const 4) s)) snd)
  let last := cons.comp (pair (pair (snd.comp e) y) (const []))
  let tail := cons.comp (pair (pair x y) last)
  cons.comp (pair (pair (fst.comp e) x) tail)

def expandPaths : Fast (fun z : Nat × Edges => Model.expandPaths z.1 z.2) :=
  concatMap (rangeN.comp (lengthN.comp snd)) expandEdge

private theorem member_iff (es : Edges) (i j : Nat) :
    0 < (es.filter (fun e => decide (e.1=i) && decide (e.2=j))).length ↔ (i,j) ∈ es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    by_cases hu : u=i
    · by_cases hv : v=j
      · simp [hu,hv]
      · simp [hu,hv,Ne.symm hv,ih]
    · simp [hu,Ne.symm hu,ih]

def member : Fast (fun z : (Edges × Nat) × Nat => decide ((z.1.2,z.2) ∈ z.1.1)) :=
  let same := andB (eqNat.comp (pair (fst.comp snd) (snd.comp (fst.comp fst))))
    (eqNat.comp (pair (snd.comp snd) (snd.comp fst)))
  let found := lengthN.comp (select (fst.comp fst) same)
  (ltNat.comp (pair (const 0) found)).congr (fun z => by
    simp only [member_iff])

def rowOrder : Fast (fun z : Nat × Edges => Model.rowOrder z.1 z.2) :=
  let us := rangeN.comp fst
  let test := andB (ltNat.comp (pair (snd.comp fst) snd))
    (member.comp (pair (pair (snd.comp (fst.comp fst)) (snd.comp fst)) snd))
  concatMap us (each (select (us.comp fst) test) (pair (snd.comp fst) snd))

def prepare : Fast Model.prepare :=
  let s := plus.comp (pair fst (lengthN.comp edges))
  let n := times.comp (pair (const 5) s)
  let k := plus.comp (pair (fst.comp snd) (times.comp (pair (const 4) s)))
  let paths := expandPaths.comp (pair s edges)
  pair n (pair k (rowOrder.comp (pair n paths)))

end Program

end Gamma.Reduction.Machine
