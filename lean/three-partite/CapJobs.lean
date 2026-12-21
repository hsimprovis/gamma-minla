import CapSum
namespace Cap.Windows
variable {m d : Nat} {W : Windows m d}
def jSum (f : Job m d → Int) : Int := sum m (fun i => f (.inl i)) + sum d (fun t => f (.inr t))
def ones : Job m d → Int := fun _ => 1
namespace Ext
open Classical
variable (E : W.Ext)
noncomputable def prev (i j : Job m d) : Int := if E.lt i j then 1 else 0
noncomputable def completion (p : Job m d → Int) (j : Job m d) : Int :=
  p j + jSum (fun i => E.prev i j * p i)
noncomputable def objective (p w : Job m d → Int) := jSum (fun j => w j * E.completion p j)
end Ext
end Cap.Windows
