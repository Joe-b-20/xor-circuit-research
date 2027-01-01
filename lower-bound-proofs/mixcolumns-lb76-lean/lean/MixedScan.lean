import MixedFamily
namespace MC.Side.Optimal
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem classified : catalogue 5 known = true := by native_decide
#print axioms classified
end MC.Side.Optimal
