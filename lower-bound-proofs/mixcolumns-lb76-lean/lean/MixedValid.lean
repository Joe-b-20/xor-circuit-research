import MixedCheck
namespace MC.Side.Optimal.Check
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem good : verified table = true := by native_decide
#print axioms good
end MC.Side.Optimal.Check
