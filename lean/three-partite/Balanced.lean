import Gadgets

namespace Gamma.Reduction.Small.Balanced
open Gadgets

def xoff : Corner → Int | .B => 2 | .D => 4 | .A => 27 | .C => 30
def yoff : Corner → Int | .B => 7 | .D => 11 | .A => 3 | .C => 9

def internalPair (u v : Corner) (b c : Bool) : Int :=
  count u * count v * pairCost (xoff u - xoff v) (yoff u - yoff v) b c

def internalEnergy (b d a c : Bool) : Int :=
  internalPair .B .D b d + internalPair .B .A b a + internalPair .B .C b c +
  internalPair .D .A d a + internalPair .D .C d c + internalPair .A .C a c

theorem internalGap (b d a c : Bool) :
    if a = b ∧ c = !b ∧ d = !b then internalEnergy b d a c = 0
    else 2 ≤ internalEnergy b d a c := by
  cases b <;> cases d <;> cases a <;> cases c <;> decide

def term (x y : Int) (r t : Bool) (a : Corner) : Int :=
  count a * pairCost (x - xoff a) (y - yoff a) t (color r a)

def probe (x y : Int) (r t : Bool) : Int :=
  term x y r t .B + term x y r t .D + term x y r t .A + term x y r t .C

theorem localCost (r : Bool) :
    min (probe 25 0 r false) (probe 25 0 r true) = if r then 4 else 5 := by
  cases r <;> decide

theorem bonusCost (r : Bool) :
    min (probe 25 2 r false) (probe 25 2 r true) = if r then 4 else 2 := by
  cases r <;> decide

end Gamma.Reduction.Small.Balanced
