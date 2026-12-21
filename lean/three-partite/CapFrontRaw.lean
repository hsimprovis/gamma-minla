import CapProgram
import CapLayout
import CapEnergyUnary

namespace Cap.Machine
open Layout
variable {n e R : Nat}

def Input.ofSource (P : Source n e R) (k : Nat) : Input where
  n := n
  e := e
  k := k
  u i := if h : i < e then (P.u ⟨i,h⟩).val else 0
  v i := if h : i < e then (P.v ⟨i,h⟩).val else 0

namespace Raw
variable (P : Source n e R)

/-- Number of short jobs per vertex, and the two coordinates recovered
from the row-major numbering. -/
def width := (P.last + 1) * P.N.H
def splitAt := n * width P
def vertex (i : Nat) := i / width P
def pos (i : Nat) := i % width P / P.N.H
def shortBase (i : Nat) := vertex P i * (P.last+2) + pos P i

def start (u v : Nat) := u * (P.last+2) + (2*n-1-v)*(2*R)
def finish (u v : Nat) := v * (P.last+2) + ((n-1-u)*(2*R)+1)

def endpoint (I : Input) (right : Bool) (i : Nat) : Nat :=
  if i < splitAt P then 4*shortBase P i + (if right then 7 else 1)
  else
    let f := i - splitAt P
    4 * (if right then finish P (I.u f) (I.v f) else start P (I.u f) (I.v f)) + 4

def fee (f : Fin e) : Nat :=
  4 * (finish P (P.u f).val (P.v f).val - start P (P.u f).val (P.v f).val)

def correction (i : Nat) : Int :=
  if i < splitAt P ∧ pos P i = 0 then
    sum e (fun f =>
      (if vertex P i = (P.u f).val then (fee P f : Int) else 0) +
      (if vertex P i = (P.v f).val then (fee P f : Int) else 0)) - 1
  else 0

theorem endpoints (I : Input)
    (hu : ∀ f : Fin e, I.u f.val = (P.u f).val)
    (hv : ∀ f : Fin e, I.v f.val = (P.v f).val) (i : Fin P.m) :
    endpoint P I false i.val = P.W.a i ∧ endpoint P I true i.val = P.W.b i := by
  change _ = P.low (read i) ∧ _ = P.high (read i)
  by_cases h : i.val < splitAt P
  · simp only [endpoint, h, ↓reduceIte, Bool.false_eq_true]
    unfold splitAt width at h
    simp only [Layout.read,dif_pos h]
    exact ⟨rfl,rfl⟩
  · let f : Fin e := ⟨i.val - splitAt P, by
      have hi : i.val < splitAt P + e := i.isLt
      omega⟩
    have hU : I.u (i.val - splitAt P) = (P.u f).val := hu f
    have hV : I.v (i.val - splitAt P) = (P.v f).val := hv f
    simp only [endpoint,h,↓reduceIte,Bool.false_eq_true,hU,hV]
    unfold splitAt width at h
    simp only [Layout.read,dif_neg h]
    exact ⟨rfl,rfl⟩

theorem unary (i : Fin P.m) : correction P i.val = P.G.unary i := by
  change _ = P.G.adjustment (P.label (read i))
  by_cases h : i.val < splitAt P
  · have h' : i.val < n*((P.last+1)*P.N.H) := h
    simp only [Layout.read,dif_pos h',Source.label,Windows.Geo.adjustment,
      Windows.Geo.origin,Windows.Geo.credit,Sum.inl.injEq,Prod.mk.injEq]
    by_cases hz : pos P i.val = 0
    · have ht : i.val % ((P.last+1)*P.N.H) / P.N.H = 0 := hz
      simp only [correction,h,hz,ht, and_true, ↓reduceIte,Fin.ext_iff]
      rfl
    · have ht : i.val % ((P.last+1)*P.N.H) / P.N.H ≠ 0 := hz
      simp [correction,hz,ht,sconst]
  · have h' : ¬ i.val < n*((P.last+1)*P.N.H) := h
    simp [Layout.read,h',Source.label,Windows.Geo.adjustment,Windows.Geo.origin,
      Windows.Geo.credit,sconst,correction,h]

theorem bound (k : Nat) : P.G.network.bound k =
    (P.N.H : Int) * sum e (fun f => (fee P f : Int)) -
       (P.N.H : Int)*k + ((P.N.H / 2 : Nat) : Int) := by
  have ht : (P.N.H : Int) / 2 = ((P.N.H / 2 : Nat) : Int) := by omega
  change (P.N.H : Int) * P.G.network.baseSum - _ + (P.N.H : Int) / 2 = _
  rw [ht]
  simp only [Gamma.CapEnergy.Network.baseSum,Gamma.CapEnergy.Network.edges,
    List.map_map,Function.comp_def,Gamma.CapEnergy.Port.toEdge,Windows.Geo.network,
    Nat.min_self]
  rfl
end Raw
end Cap.Machine
