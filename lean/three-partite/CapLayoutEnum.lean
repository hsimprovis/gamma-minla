import CapUpperGeo
import CapSum

namespace Cap.Windows.Geo
open Gamma.CapEnergy
variable {m d n e R : Nat} {W : Windows m d} {N : Network n e}

/-- The short jobs are indexed by vertex, position and copy.
Every edge has one long job. -/
structure Enumeration (G : Geo W N R) (last : Nat) where
  short : Fin n → Fin (last+1) → Fin N.H → Fin m
  long : Fin e → Fin m
  uniform : ∀ v, N.last v = last
  job_short : ∀ v t i, G.job (short v t i) = .inl (v,t.val)
  job_long : ∀ f, G.job (long f) = .inr f
  short_inj : ∀ v t i j, short v t i = short v t j → i = j
  long_inj : ∀ f g, long f = long g → f = g
  covered : ∀ i, (∃ v t r, short v t r = i) ∨ (∃ f, long f = i)
  sum_eq : ∀ F : Fin m → Int, sum m F =
    sum n (fun v => sum (last+1) (fun t => sum N.H (fun i => F (short v t i)))) +
    sum e (fun f => F (long f))

end Cap.Windows.Geo
