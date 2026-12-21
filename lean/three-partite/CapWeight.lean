import CapJobs
import CapGuard
namespace Cap.Windows
variable {m d : Nat} (W : Windows m d) (u : Fin m → Int)
def signed : Job m (d * W.scale u) → Int
  | .inl i => W.price i
  | .inr t => W.pot u (t.val+1) - W.pot u t.val
def shift : Int := 10 * ((m : Int) + (d * W.scale u : Nat) + 1)^2
def weights (x : Job m (d * W.scale u)) := W.shift u + W.signed u x
def durations (x : Job m (d * W.scale u)) := W.shift u - W.signed u x
end Cap.Windows
