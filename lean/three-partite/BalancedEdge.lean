import Balanced
import PointScore
import PointList

namespace Gamma.Reduction.Small.Balanced
open Gadgets (Corner color count pairCost comparable magnitude)
open Gamma.Reduction.Geo

theorem firstCost (q : Int) (hq : 31 ≤ q) (r t : Bool) :
    probe (q+16) 5 r t = if t = r then (if t then 2*(q-11) else 4) else 0 := by
  cases r <;> cases t <;>
    simp (disch := omega) [probe, term, count, pairCost, comparable, xoff, yoff, color, magnitude] <;>
    omega

theorem lastCost (q : Int) (hq : 31 ≤ q) (r t : Bool) :
    probe 16 (q+5) r t =
      if t = r then (if t then 14 else q-2) else (if t then 24 else 2*(q-6)) := by
  cases r <;> cases t <;>
    simp (disch := omega) [probe, term, count, pairCost, comparable, xoff, yoff, color, magnitude] <;>
    omega

theorem interiorCost (q p : Int) (hq : 31 ≤ q) (hp : 31 ≤ p) (r t : Bool) :
    probe (q+16) (p+5) r t + (if r then 18 else 0) =
      if t then 3*q+10 else 3*p+2 := by
  cases r <;> cases t <;>
    simp (disch := omega) [probe, term, count, pairCost, comparable, xoff, yoff, color, magnitude] <;>
    omega

theorem exteriorCost (q p : Int) (h : (q ≤ -31 ∧ 31 ≤ p) ∨ (p ≤ -31 ∧ 31 ≤ q))
    (r t : Bool) : probe (q+16) (p+5) r t = 0 := by
  have hz (a : Corner) : term (q+16) (p+5) r t a = 0 := by
    have hu : ¬ comparable (q+16-xoff a) (p+5-yoff a) := by
      cases a <;> simp [comparable,xoff,yoff] <;> omega
    simp [term, pairCost, hu]
  simp [probe, hz]

def shifted (i j z : Nat) (r : Nat → Bool) (t : Bool) :=
  probe (((j:Int)-(z:Int))*32+16) (((z:Int)-(i:Int))*32+5) (r z) t

def inside (d k : Int) (t : Bool) : Int :=
  if t then 96*k*d-48*k*(k+1)+10*k else 48*k*(k+1)+2*k

theorem inside_step (d k : Int) (t : Bool) :
    inside d k t + (if t then 3*((d-(k+1))*32)+10 else 3*((k+1)*32)+2) =
    inside d (k+1) t := by
  cases t <;> simp [inside] <;> grind

theorem inside_end (d : Nat) (hd : 0 < d) (t : Bool) :
    inside d (d-1:Nat) t = 96*(choose2 d:Int) + (if t then 10 else 2)*((d-1:Nat):Int) := by
  have c := congrArg (Int.ofNat) (choose2_double d)
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.cast_ofNat_Int] at c
  have h : ((d-1:Nat):Int)+1 = d := by omega
  cases t <;> simp only [inside, h] <;> grind

end Gamma.Reduction.Small.Balanced
