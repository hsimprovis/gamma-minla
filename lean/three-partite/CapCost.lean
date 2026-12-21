import CapSum
namespace Cap.Windows
variable {m d : Nat} (W : Windows m d)
def coeff (i j : Fin m) : Int := (W.a j : Int) - W.a i + W.b j - W.b i
instance (i j : Fin m) : Decidable (W.cross i j) := by unfold cross; infer_instance
def pair (z : Fin m → Bool) (i j : Fin m) : Int :=
  if W.cross i j ∧ z i = z j then W.coeff i j else 0
def energy (u : Fin m → Int) (z : Fin m → Bool) : Int :=
  sum m (fun i => (if z i then u i else 0) + sum m (W.pair z i))
end Cap.Windows
