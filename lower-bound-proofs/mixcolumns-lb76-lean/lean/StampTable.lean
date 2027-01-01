import Stamp
namespace MC.PrivateHelper
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
theorem checked (t : Bool) : works t = true := by cases t <;> native_decide

theorem good (t : Bool) (l : Mask) :
    test t (((tagged t)[l]?).getD []) = true := by
  cases z : (tagged t)[l]? with
  | none => rfl
  | some S =>
      exact List.all_eq_true.mp (checked t) (l,S)
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr z)
#print axioms MC.PrivateHelper.good
end MC.PrivateHelper
