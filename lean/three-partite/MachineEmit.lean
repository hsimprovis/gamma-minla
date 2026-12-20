import MachineBuild

/-! Execute the physical graph expansion, both adjacency matrices, the
common load vector, the length threshold and the scheduling threshold. -/
namespace Gamma.Reduction.Machine.Program
open Fast
open Model (Input Output Triple Compressed)

def middle : Fast (fun z : List Triple × Nat => Model.middle z.1 z.2) :=
  let copies := rangeN.comp (snd.comp (snd.comp snd))
  let tag := pair (const 1) (pair (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst))))
  let vs := concatMap fst (each copies tag)
  headD.comp (pair (dropN.comp (pair snd vs)) (const (1,0,0)))

def vertex : Fast (fun z : Compressed × Nat => Model.vertex z.1.1 z.1.2.1 z.2) :=
  let a := fst.comp fst
  let a2 := times.comp (pair (const 2) a)
  let source := pair (const 0) (pair (succN.comp snd) (const 0))
  let sink := pair (const 2) (pair (succN.comp (minus.comp (pair snd a))) (const 0))
  let inside := middle.comp (pair (fst.comp (snd.comp fst)) (minus.comp (pair snd a2)))
  Fast.cond (ltNat.comp (pair snd a)) source (Fast.cond (ltNat.comp (pair snd a2)) sink inside)

def adjacent : Fast (fun z : Triple × Triple => Model.adjacent z.1 z.2) :=
  let u := fst.comp fst
  let v := fst.comp snd
  let sink := eqNat.comp (pair v (const 2))
  let within := leNat.comp (pair (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
  let above := leNat.comp (pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp fst)))
  Fast.cond (eqNat.comp (pair u (const 0)))
    (orB sink (andB (eqNat.comp (pair v (const 1))) within))
    (andB (andB (eqNat.comp (pair u (const 1))) sink) above)

def forward : Fast (fun z : (Compressed × Nat) × Nat => Model.arc z.1.1 z.1.2 z.2) :=
  adjacent.comp (pair (vertex.comp fst) (vertex.comp (pair (fst.comp fst) snd)))

def reverse : Fast (fun z : (Compressed × Nat) × Nat => Model.arc z.1.1 z.2 z.1.2) :=
  adjacent.comp (pair (vertex.comp (pair (fst.comp fst) snd)) (vertex.comp fst))

def emit : Fast Model.emit :=
  let n := plus.comp (pair (times.comp (pair (const 2) fst)) (blockMass.comp (fst.comp snd)))
  let us := rangeN.comp n
  let rows := each us (each (us.comp fst) forward)
  let dual := each us (each (us.comp fst) reverse)
  let incoming := lengthN.comp (select (us.comp fst) reverse)
  let outgoing := lengthN.comp (select (us.comp fst) forward)
  let loads := each us (minus.comp (pair (plus.comp (pair (n.comp fst) incoming)) outgoing))
  let c := snd.comp snd
  let shift := half.comp (times.comp (pair ((power 2).comp n) (succN.comp n)))
  let cap := plus.comp (pair (minNat.comp (pair c ((power 3).comp n))) shift)
  pair n (pair rows (pair dual (pair loads (pair c cap))))

def reduction : Fast Model.run := emit.comp compile

end Gamma.Reduction.Machine.Program
