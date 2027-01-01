import CutScan
namespace MC.Cut
set_option maxRecDepth 7000
theorem testA : certified (fee false) 8 sameBit = true := by native_decide
theorem testB : certified (fee true) 6 nextBit = true := by native_decide
theorem testHub : certified (fun _ _ => 0) 3 nextBit = true := by native_decide
end MC.Cut
