import CapSum
namespace Cap.Machine
structure Input where
  n : Nat
  e : Nat
  k : Nat
  u : Nat → Nat
  v : Nat → Nat

inductive Op where
  | add | sub | mul | div | mod | lt | eq | min | max
def Op.apply : Op → Int → Int → Int
  | .add, a,b => a+b
  | .sub, a,b => a-b
  | .mul, a,b => a*b
  | .div, a,b => (a.toNat / b.toNat : Nat)
  | .mod, a,b => (a.toNat % b.toNat : Nat)
  | .lt, a,b => if a < b then 1 else 0
  | .eq, a,b => if a = b then 1 else 0
  | .min, a,b => Min.min a b
  | .max, a,b => Max.max a b

inductive Expr : Type → Type 1 where
  | num {V} (k : Int) : Expr V
  | n {V} : Expr V
  | e {V} : Expr V
  | k {V} : Expr V
  | var {V} (v : V) : Expr V
  | read {V} (right : Bool) (f : Expr V) : Expr V
  | bin {V} (o : Op) (a b : Expr V) : Expr V
  | branch {V} (c a b : Expr V) : Expr V
  | loop {V} (bound : Expr V) (body : Expr (Option V)) : Expr V

def push {V : Type} (s : V → Int) (i : Nat) : Option V → Int
  | none => i
  | some v => s v

namespace Expr
variable {V : Type} (I : Input)
def eval : {V : Type} → Expr V → (V → Int) → Int
  | _, .num j, _ => j
  | _, .n, _ => I.n
  | _, .e, _ => I.e
  | _, .k, _ => I.k
  | _, .var v, s => s v
  | _, .read right f,s => (if right then I.v else I.u) (eval f s).toNat
  | _, .bin o a b,s => o.apply (eval a s) (eval b s)
  | _, .branch c a b,s => if eval c s ≠ 0 then eval a s else eval b s
  | _, .loop f b,s => sum (eval f s).toNat (fun i => eval b (push s i.val))

def steps : {V : Type} → Expr V → (V → Int) → Nat
  | _, .num _, _ | _, .n, _ | _, .e, _ | _, .k, _ | _, .var _, _ => 1
  | _, .read _ f,s => steps f s + 1
  | _, .bin _ a b,s => steps a s + steps b s + 1
  | _, .branch c a b,s => steps c s + (if eval I c s ≠ 0 then steps a s else steps b s) + 1
  | _, .loop f b,s => steps f s + 1 +
      ((List.finRange (eval I f s).toNat).map fun i => steps b (push s i.val) + 1).sum
end Expr
end Cap.Machine
