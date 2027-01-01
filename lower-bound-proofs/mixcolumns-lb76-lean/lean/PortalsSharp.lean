import PortalsResult
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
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

/-- Replace chronological gate 57 by three gates, reusing values from 27 and 33. -/
def edge : List Gate :=
  let L := witness.reverse
  let patch : List Gate :=
    [(0x8408008c,0x80000080),(0x8408008c,0x10101),(0x408000c,0x8409018d)]
  (L.take 57 ++ patch ++ L.drop 58).reverse

def scan (F : List Gate) (r : Nat) :=
  (positions.flatMap fun i => (F.filter (dues F i)).map fun g => (i,g)).filter
    fun a => block a.1 == r && Flow.incoming F a.1 a.2 != 0

theorem scanEq (w : tableOK F) (r : Nat) : scan F r = arrivals F r := by
  have h : (positions.flatMap fun i => (F.filter (dues F i)).map fun g => (i,g)) =
      Lens.slots F := by
    unfold Lens.slots
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i s;rw [equalDues w s]
  rw [scan,h];rfl

def a0 : Spot := (0,(0x4000004,0x80080088))
def a1 : Spot := (0,(0x80008,0x80000080))

theorem edgeOK : Valid edge ∧ edge.length = 90 ∧ routedCost edge = 92 ∧
    repeats edge = 2 ∧ Routes.absent edge = 0 ∧ arrivals edge 0 = [a0,a1] ∧
    signal edge a0 = 0x4000004 ∧ signal edge a1 = 0x80008 := by
  have v : Lens.test edge ∧ edge.length = 90 ∧ numbers edge = (92,2,0,88) ∧
      scan edge 0 = [a0,a1] ∧ signal edge a0 = 0x4000004 ∧ signal edge a1 = 0x80008 := by
    native_decide
  obtain ⟨p,w⟩ := Lens.sound v.1
  obtain ⟨_,l,z,x,b⟩ := v
  rw [checked w] at z
  simp only [Prod.mk.injEq] at z
  exact ⟨p,l,z.1,z.2.1,z.2.2.1,(scanEq w 0).symm.trans x,b⟩

theorem sharpPair :
    (∀ F r a b, Valid F → arrivals F r = [a,b] → signal F a ≠ signal F b → 92 ≤ routedCost F) ∧
    (∃ F r a b, Valid F ∧ arrivals F r = [a,b] ∧ signal F a ≠ signal F b ∧
      routedCost F = 92 ∧ repeats F = 2 ∧ F.length = 90) := by
  obtain ⟨p,l,u,y,_,h,v,z⟩ := edgeOK
  refine ⟨fun _ _ _ _ w t n => Nat.le_of_not_gt (fun e => n (pairLaw w (by omega) t)),
    edge,0,a0,a1,p,h,?_,u,y,l⟩
  rw [v,z];decide

#print axioms sharpPair

end
end MC.Cut.Strip.Portals
