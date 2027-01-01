import PlaneScan
namespace MC.Side.PlaneScan
set_option maxHeartbeats 0
theorem checked : planes.all (fun S => spans S && branch S (check S) 3 []) := by native_decide
theorem included : ∀ x y : Low, planes.any fun S => ([0,x,y,x ^^^ y] : List Low).all S.contains := by native_decide
end MC.Side.PlaneScan
