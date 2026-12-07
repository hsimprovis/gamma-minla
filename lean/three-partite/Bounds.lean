import Data
namespace Gamma.Example
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem freeCheck : (bounds false).all (checkAt graph (legal graph) (bounds false)) = true := by
  decide +kernel

theorem endCheck : (bounds true).all (checkAt graph (allowed graph 0 1) (bounds true)) = true := by
  decide +kernel
end Gamma.Example
