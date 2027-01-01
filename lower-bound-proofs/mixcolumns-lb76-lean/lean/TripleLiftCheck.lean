import TripleLiftCore
namespace MC.Side.TripleLift
set_option maxHeartbeats 0
theorem checked : Optimal.table.all test = true := by native_decide
end MC.Side.TripleLift
