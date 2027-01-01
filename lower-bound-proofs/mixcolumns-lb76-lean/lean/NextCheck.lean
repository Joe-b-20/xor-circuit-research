import Clashes
namespace MC.Lane
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
theorem nextOK (t : Bool) : noNext t = true := by cases t <;> native_decide
end MC.Lane
