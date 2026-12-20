import MachineRanges
import MachineMap
import MachineModel

/-! Compile the list presentation by composition of executable programs.
The type of each term checks its mathematical meaning. No function from
the mathematical specification is an instruction of the machine. -/
namespace Gamma.Reduction.Machine.Program
open Fast
open Model (Input Output Triple Compressed)

variable {A B C : Type} [Data A] [Data B] [Data C]

def each {xs : A → List B} {f : A × B → C} (p : Fast xs) (q : Fast f) :
    Fast (fun x => (xs x).map fun y => f (x,y)) :=
  Fast.map (f := fun x y => f (x,y)) p q

def concatMap {xs : A → List B} {f : A × B → List C} (p : Fast xs) (q : Fast f) :
    Fast (fun x => (xs x).flatMap fun y => f (x,y)) :=
  Fast.flatMap (f := fun x y => f (x,y)) p q

def select {xs : A → List B} {f : A × B → Bool} (p : Fast xs) (q : Fast f) :
    Fast (fun x => (xs x).filter fun y => f (x,y)) :=
  Fast.filter (f := fun x y => f (x,y)) p q

def andB {f g : A → Bool} (p : Fast f) (q : Fast g) :
    Fast (fun x => f x && g x) :=
  (Fast.cond p q (const false)).congr (fun x => by cases f x <;> rfl)

def orB {f g : A → Bool} (p : Fast f) (q : Fast g) :
    Fast (fun x => f x || g x) :=
  (Fast.cond p (const true) q).congr (fun x => by cases f x <;> rfl)

def power (k : Nat) : Fast (fun n : Nat => n^k) :=
  match k with
  | 0 => (const 1).congr (fun n => (Nat.pow_zero n).symm)
  | k+1 => (times.comp (pair (power k) ident)).congr (fun n => (Nat.pow_succ n k).symm)

def quarterN : Fast (fun n : Nat => n/4) :=
  (half.comp half).congr (fun n => Nat.div_div_eq_div_mul n 2 2)

def lookup : Fast (fun x : (Input × Nat) × Nat =>
    decide (x.1.2 < x.2) && (x.1.1.2.2.drop (x.1.2*x.1.1.1+x.2)).headD false) :=
  let i := snd.comp fst
  let src := fst.comp fst
  let j := snd
  let idx := plus.comp (pair (times.comp (pair i (fst.comp src))) j)
  andB (ltNat.comp (pair i j))
    (headD.comp (pair (dropN.comp (pair idx (snd.comp (snd.comp src)))) (const false)))

def edges : Fast (fun x : Input => Model.edges x.1 x.2.2) :=
  let us := rangeN.comp fst
  concatMap us (each (select (us.comp fst) lookup) (pair (snd.comp fst) snd))

def spacing : Fast Model.L := const 32

def scaleFactor : Fast Model.T :=
  times.comp (pair (const 262144) ((power 3).comp (plus.comp (pair (const 1) ident))))

def limit : Fast Model.U :=
  times.comp (pair (plus.comp (pair ident (const 2))) spacing)

abbrev Env := Nat × Nat × List (Nat × Nat)
def coreCount : Fast (fun z : Env => Model.M z.1 z.2.2) :=
  let s := plus.comp (pair (const 1) fst)
  let e := lengthN.comp (snd.comp snd)
  times.comp (pair (times.comp (pair (const 4096) ((power 2).comp s)))
    ((power 2).comp (plus.comp (pair s e))))

def localCount : Fast (fun z : Env × Nat => Model.h z.1.1 z.1.2.2 z.2) :=
  let l := spacing.comp (fst.comp fst)
  let i := snd.comp fst
  let terms := each (snd.comp (snd.comp fst))
    (Fast.cond (eqNat.comp (pair (fst.comp snd) i))
      (minus.comp (pair (snd.comp snd) i)) (const 0))
  plus.comp (pair (half.comp l) (times.comp (pair l (sumN.comp terms))))

def bonusCount : Fast (fun z : Env × Nat => Model.bonus z.1.2.2 z.2) :=
  let i := snd.comp fst
  let a := fst.comp snd
  let j := snd.comp snd
  let k := predN.comp (minus.comp (pair j a))
  let start := plus.comp (pair (times.comp (pair (const 4) k)) (const 13))
  let interior := andB (ltNat.comp (pair a i)) (ltNat.comp (pair i j))
  let term := Fast.cond (eqNat.comp (pair a i)) start
    (Fast.cond (eqNat.comp (pair j i)) (const 5) (Fast.cond interior (const 9) (const 0)))
  sumN.comp (each (snd.comp (snd.comp fst)) term)

def choose : Fast Model.choose :=
  half.comp (times.comp (pair ident predN))

def target : Fast (fun x : Env => Model.target x.1 x.2.1 x.2.2) :=
  let l := spacing.comp fst
  let m := coreCount
  let h := sumN.comp (each (rangeN.comp fst) localCount)
  let g := sumN.comp (each (rangeN.comp fst) bonusCount)
  let d := minus.comp (pair (snd.comp snd) (fst.comp snd))
  let price := plus.comp (pair (plus.comp (pair (times.comp (pair (const 96) (choose.comp d)))
    (times.comp (pair (const 10) (predN.comp d))))) (const 24))
  let z := sumN.comp (each (snd.comp snd) price)
  let locals := plus.comp (pair (times.comp (pair (const 5) h)) (times.comp (pair (const 2) g)))
  let c := times.comp (pair m (plus.comp (pair locals z)))
  let ml := times.comp (pair m l)
  minus.comp (pair (plus.comp (pair c (quarterN.comp ml)))
    (times.comp (pair (fst.comp snd) (half.comp ml))))

def node : Fast (fun z : Nat × Nat × Nat × Nat => Model.node z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  pair (succN.comp (fst.comp snd))
    (pair (minus.comp (pair (succN.comp (limit.comp fst)) (fst.comp (snd.comp snd))))
      (snd.comp (snd.comp snd)))

def site : Fast (fun z : Env × Nat => Model.site z.1.1 z.1.2.2 z.2) :=
  let n := fst.comp fst
  let l := spacing.comp n
  let m := coreCount.comp fst
  let x := times.comp (pair snd l)
  let y := times.comp (pair (minus.comp (pair n snd)) l)
  let add := fun (a b : Nat) {f : Env × Nat → Nat} (c : Fast f) =>
    node.comp (pair n (pair (plus.comp (pair x (const a))) (pair (plus.comp (pair y (const b))) c)))
  let m2 := times.comp (pair (const 2) m)
  let row := cons.comp (pair (add 25 2 bonusCount) (const []))
  let row := cons.comp (pair (add 25 0 localCount) row)
  let row := cons.comp (pair (add 30 9 m) row)
  let row := cons.comp (pair (add 27 3 m2) row)
  let row := cons.comp (pair (add 4 11 m2) row)
  cons.comp (pair (add 2 7 m) row)

def points : Fast (fun z : Env => Model.points z.1 z.2.2) :=
  let n := fst.comp fst
  let l := spacing.comp n
  let x := times.comp (pair (snd.comp snd) l)
  let y := times.comp (pair (minus.comp (pair n (fst.comp snd))) l)
  let one := node.comp (pair n (pair (plus.comp (pair x (const 16)))
    (pair (plus.comp (pair y (const 5))) (const 1))))
  append.comp (pair (concatMap (rangeN.comp fst) site) (each (snd.comp snd) one))

def blockMass : Fast Model.mass :=
  sumN.comp (each ident (snd.comp (snd.comp snd)))

def shared : Fast (fun z : Triple × Triple => Model.shared z.1 z.2) :=
  plus.comp (pair (minNat.comp (pair (fst.comp fst) (fst.comp snd)))
    (minNat.comp (pair (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))))

def contribution : Fast (fun z : List Triple × Nat => Model.contribution z.1 z.2) :=
  let b := headD.comp (pair (dropN.comp (pair snd fst)) (const (0,0,0)))
  let m := snd.comp (snd.comp b)
  let diagonal := times.comp (pair (choose.comp m) (shared.comp (pair b b)))
  let rest := dropN.comp (pair (succN.comp snd) fst)
  let cross := times.comp (pair (times.comp (pair (m.comp fst) (snd.comp (snd.comp snd))))
    (shared.comp (pair (b.comp fst) snd)))
  plus.comp (pair diagonal (sumN.comp (each rest cross)))

def pairs : Fast Model.pairSum := sumN.comp (each (rangeN.comp lengthN) contribution)

abbrev TransferInput := Nat × Nat × Nat × List Triple

def blocks : Fast (fun z : TransferInput =>
    (z.1, z.1, z.2.2.1 * Model.mass z.2.2.2 * 512) ::
      z.2.2.2.map (fun p => (p.1, p.2.1, z.2.2.1*p.2.2))) :=
  let t := fst.comp (snd.comp snd)
  let bs := snd.comp (snd.comp snd)
  let k := times.comp (pair (times.comp (pair t (blockMass.comp bs))) (const 512))
  let scale := pair (fst.comp snd) (pair (fst.comp (snd.comp snd))
    (times.comp (pair (t.comp fst) (snd.comp (snd.comp snd)))))
  cons.comp (pair (pair fst (pair fst k)) (each bs scale))

def transfer : Fast (fun z : TransferInput => Model.transfer z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  let t := fst.comp (snd.comp snd)
  let k := times.comp (pair (times.comp (pair t (blockMass.comp (snd.comp (snd.comp snd))))) (const 512))
  let square := (power 2).comp fst
  let term := times.comp (pair (plus.comp (pair (fst.comp snd) (fst.comp (snd.comp snd))))
    (snd.comp (snd.comp snd)))
  let arcs := plus.comp (pair square (sumN.comp (each blocks term)))
  let shift := minus.comp (pair ((power 3).comp fst) square)
  let coef := minus.comp (pair (times.comp (pair (const 2) square)) fst)
  let base := plus.comp (pair (plus.comp (pair (plus.comp (pair arcs shift))
    (times.comp (pair k coef)))) (pairs.comp blocks))
  let targetCost := times.comp (pair ((power 2).comp t) (fst.comp snd))
  pair fst (pair blocks (plus.comp (pair base targetCost)))

def build : Fast (fun x : Env => Model.build x.1 x.2.1 x.2.2) :=
  transfer.comp (pair (times.comp (pair (const 2) (plus.comp (pair (limit.comp fst) (const 2)))))
    (pair target (pair (scaleFactor.comp fst) points)))

def compile : Fast (fun x : Input => Model.build x.1 x.2.1 (Model.edges x.1 x.2.2)) :=
  let env : Fast (fun x : Input => (x.1, x.2.1, Model.edges x.1 x.2.2)) :=
    pair fst (pair (fst.comp snd) edges)
  Fast.comp (f := fun x : Env => Model.build x.1 x.2.1 x.2.2)
    (g := fun x : Input => (x.1, x.2.1, Model.edges x.1 x.2.2)) build env

end Gamma.Reduction.Machine.Program
