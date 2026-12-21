import CapLayoutSize
import CapSigned
import CapClip
import CapDimension
import CapTriangle
import CapEnergyBridge

namespace Cap.Layout.Source
open Windows
variable {n e R : Nat} (P : Source n e R)
def guards := P.D * P.W.scale P.G.unary
def order : Windows P.m P.guards := P.W.scaled P.G.unary
def weight : Job P.m P.guards → Int := P.W.weights P.G.unary
def duration : Job P.m P.guards → Int := P.W.durations P.G.unary
def wRaw (k : Nat) := P.W.target P.G.unary (P.G.network.bound k) +
  P.W.shift P.G.unary * triangleSum P.m P.guards
def uRaw (k : Nat) := P.wRaw k - ((P.m : Int) + P.guards + 1) * jSum (P.W.signed P.G.unary)
def weighted (k : Nat) := clip P.m P.guards (P.wRaw k)
def unweighted (k : Nat) := clip P.m P.guards (P.uRaw k)
end Cap.Layout.Source
