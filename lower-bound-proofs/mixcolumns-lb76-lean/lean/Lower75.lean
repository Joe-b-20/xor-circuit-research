import ColorCount
namespace MC
open MC.Reverse

/-- Any straight-line program for forward MixColumns requires at least
75 XORs. No bound on depth or restriction on sharing or cancellations. -/
theorem unrestricted75 {gs : List Gate} (hc : Computes gs) : 75 ≤ gs.length :=
  conditional75
    (fun _ ok fr _ => repeatBound ok fr)
    (fun _ ok fr _ _ => ⟨ordinaryProved ok fr, jointlyProved ok fr⟩)
    (fun _ ok fr _ _ _ => ordinaryProved ok fr)
    hc

theorem interval75 :
    (∀ gs, Computes gs → 75 ≤ gs.length) ∧
    (∃ gs, Computes gs ∧ gs.length = 88) :=
  ⟨fun _ hc => unrestricted75 hc, upper88⟩

#print axioms MC.unrestricted75
#print axioms MC.interval75
end MC
