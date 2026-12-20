import Std

/-! A first-order machine on immutable binary trees. Every instruction inspects
or constructs only a bounded number of nodes. Results carry the number of
instruction dispatches. The program language has no natural-number literals,
arithmetic, array lookups, host callbacks or externally supplied costs. -/
namespace Gamma.Reduction.Machine

inductive Tree where
  | nil
  | node (a b : Tree)
  deriving Repr, DecidableEq

def Tree.left : Tree → Tree
  | .nil => .nil
  | .node a _ => a

def Tree.right : Tree → Tree
  | .nil => .nil
  | .node _ b => b

def Tree.bit (b : Bool) : Tree := if b then .node .nil .nil else .nil

def Tree.num (n : Nat) : Tree :=
  if n = 0 then .nil else .node (.bit (n % 2 == 1)) (.num (n/2))
termination_by n
decreasing_by omega

def Tree.size : Tree → Nat
  | .nil => 1
  | .node a b => a.size + b.size + 1

inductive Code where
  | id | nil | left | right
  | pair (f g : Code)
  | comp (f g : Code)
  | branch (test yes no : Code)
  | fold (base body : Code)
  | iter (body : Code)
  deriving Repr

def foldRun (base body : Tree → Tree × Nat) : Tree → Tree → Tree × Nat
  | .nil, z => let r := base z; (r.1,r.2+1)
  | .node a b,z =>
    let r := foldRun base body b z
    let s := body (.node a (.node b (.node r.1 z)))
    (s.1,r.2+s.2+1)

/-- Iterate from the high bits. A node doubles the number of applications
by running the tail twice, then applies the body once if the low bit is set. -/
def iterRun (body : Tree → Tree × Nat) : Tree → Tree → Tree × Nat
  | .nil, z => (z,1)
  | .node a b, z =>
    let r := iterRun body b z
    let s := iterRun body b r.1
    match a with
    | .nil => (s.1,r.2+s.2+1)
    | .node _ _ => let t := body s.1; (t.1,r.2+s.2+t.2+1)

def Code.eval : Code → Tree → Tree × Nat
  | .id, x => (x,1)
  | .nil, _ => (.nil,1)
  | .left, x => (x.left,1)
  | .right, x => (x.right,1)
  | .pair f g, x =>
    let r := f.eval x
    let s := g.eval x
    (.node r.1 s.1,r.2+s.2+1)
  | .comp f g, x =>
    let r := g.eval x
    let s := f.eval r.1
    (s.1,r.2+s.2+1)
  | .branch p f g, x =>
    let r := p.eval x
    let s := match r.1 with
      | .nil => g.eval x
      | .node _ _ => f.eval x
    (s.1,r.2+s.2+1)
  | .fold f g, x => foldRun f.eval g.eval x.left x.right
  | .iter f, x => iterRun f.eval x.left x.right

end Gamma.Reduction.Machine
