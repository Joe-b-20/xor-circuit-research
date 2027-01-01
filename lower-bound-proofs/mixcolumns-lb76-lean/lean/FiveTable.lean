import FanCore
namespace MC.Five
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
theorem computed (t : Bool) : tableOK t := by cases t <;> native_decide
#print axioms MC.Five.computed
end MC.Five
