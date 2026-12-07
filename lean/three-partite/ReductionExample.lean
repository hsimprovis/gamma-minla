import Reduction

/-!
# Regression test for the explicit reduction

The input is a three-vertex star centered at 0, with target 2.
The constants come from an independent per-index computation of
shared incidences in independent_set_check.py.
-/

namespace Gamma.Reduction

def star : Graph 3 := fun u v => decide (u ≠ v ∧ (u.val = 0 ∨ v.val = 0))

def reducedStar := reduction star 2

theorem starData :
    reducedStar.A = 1280002 ∧ reducedStar.middles.length = 18 ∧
    reducedStar.size = 1568564346675084857971776249266243783091027441221224129056002650 ∧
    reducedStar.threshold =
      3149306428681884571540003551082216187231646579085014735768099724113389159191320232463307666467366066620620025206755482704585419292905 := by
  decide +kernel

end Gamma.Reduction
