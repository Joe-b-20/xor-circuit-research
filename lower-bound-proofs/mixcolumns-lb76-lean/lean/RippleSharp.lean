import RippleTriangle
import PortalsSharp
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}
variable {σ : Ink}

/-- Two checks based on replacing chronological gate 20 in the 88-gate witness. -/
def plant (patch : List Gate) : List Gate :=
  let L := witness.reverse
  (L.take 20 ++ patch ++ L.drop 21).reverse

def independent : List Gate := plant [
  (0x2000200,1),(0x4000004,8),(0x2000201,0x400000c),
  (0x600020d,0x2000200),(0x600020d,0x4000004),(0x400000d,0x2000209)]

def triangular : List Gate := plant [
  (0x2000200,1),(0x4000004,8),(1,8),(0x2000201,0x400000c),(0x600020d,9)]

def leftArm : Spot := (2,(0x4000004,8))
def rightArm : Spot := (2,(0x2000200,1))
def thirdArm : Spot := (2,(1,8))

theorem sharp93 :
    (∀ F r a d, Valid F → arrivals F r = [a,d] → Basic F a → Basic F d →
      signal F a ≠ signal F d → 93 ≤ routedCost F) ∧
    (∃ F r a d, Valid F ∧ arrivals F r = [a,d] ∧ Basic F a ∧ Basic F d ∧
      signal F a ≠ signal F d ∧ routedCost F = 93 ∧ F.length = 93) := by
  have y : Lens.test independent ∧ independent.length = 93 ∧
      (numbers independent).1 = 93 ∧ Portals.scan independent 2 = [leftArm,rightArm] ∧
      Basic independent leftArm ∧ Basic independent rightArm ∧
      signal independent leftArm ≠ signal independent rightArm := by
    unfold Basic;native_decide
  obtain ⟨p,w⟩ := Lens.sound y.1
  obtain ⟨_,g,c,s,l,t,n⟩ := y
  rw [checked w] at c
  exact ⟨fun _ _ _ _ => pair93,_,_,_,_,p,(Portals.scanEq w 2).symm.trans s,l,t,n,c,g⟩

theorem tripleExample :
    Valid triangular ∧ triangular.length = 92 ∧ routedCost triangular = 92 ∧
    arrivals triangular 2 = [thirdArm,leftArm,rightArm] ∧
    signal triangular thirdArm ∉ stage triangular ∧ signal triangular leftArm ∈ stage triangular ∧
    signal triangular rightArm ∈ stage triangular ∧ signal triangular thirdArm =
      signal triangular leftArm ^^^ signal triangular rightArm := by
  have y : Lens.test triangular ∧ triangular.length = 92 ∧ (numbers triangular).1 = 92 ∧
      Portals.scan triangular 2 = [thirdArm,leftArm,rightArm] ∧
      signal triangular thirdArm ∉ stage triangular ∧ signal triangular leftArm ∈ stage triangular ∧
      signal triangular rightArm ∈ stage triangular ∧ signal triangular thirdArm =
        signal triangular leftArm ^^^ signal triangular rightArm := by native_decide
  obtain ⟨p,w⟩ := Lens.sound y.1
  obtain ⟨_,g,c,s,b⟩ := y
  rw [checked w] at c
  exact ⟨p,g,c,(Portals.scanEq w 2).symm.trans s,b⟩

end
end MC.Cut.Strip.Ripple
