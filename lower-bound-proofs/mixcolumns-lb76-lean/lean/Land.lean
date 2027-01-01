import Atlas
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
theorem landOK (t : Bool) : land t = true := by cases t <;> native_decide
end MC.Lane
