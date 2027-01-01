import NoBranch
import Lower75

namespace MC

/-- Every unrestricted two-input XOR program computing the 32-bit forward
AES MixColumns map needs at least 76 gates. -/
theorem unrestricted76 {gs : List Gate} (hc : Computes gs) : 76 ≤ gs.length := by
  apply Lane.criterion76.mpr _ gs hc
  rintro ⟨F,T,e,a,h,n,_⟩
  exact Dense.no75 h n

theorem interval76 :
    (∀ gs, Computes gs → 76 ≤ gs.length) ∧
    (∃ gs, Computes gs ∧ gs.length = 88) :=
  ⟨fun _ hc => unrestricted76 hc,upper88⟩

#print axioms MC.unrestricted76
#print axioms MC.interval76
end MC
