import DirectBoundary
import OddPlane
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
open Physical TwoGap.Shear
noncomputable section

theorem wideEven (p : Valid F)
    (num : (F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12)
    (z : (F.filter aux2).length = 0) (n : effective F = 1) (par : evenActive F) :
    36 ≤ (F.filter charged).length := by
  have sp : quietAux F := fun g m => by have := List.length_pos_of_mem m;omega
  have out := quietExitsAux p sp (by omega)
  have u8 : direct F := uniqueHeat p out num z
  obtain ⟨K,a⟩ := concentrateDirect p out u8 n
  by_cases k : odd K
  · have := oddCharge p a par k;omega
  obtain ⟨x,mx,y,my,e,q,ne⟩ := a.displaced
  obtain ⟨c,b,r⟩ := savingsDirect p out u8 (heatBound p out num z) n a
  have := evenRead p b a.through a.live mx my e q ne n par (by simpa using k)
  omega

/-- Counts in the order (root excess, effective repeats, entries,
entries touching 1/2/4, quiet auxiliaries, charged, visible). -/
def profile7 (F : List Gate) := [over F, effective F, (F.filter incoming).length,
  (F.filter allExt).length, (F.filter aux2).length, (F.filter charged).length, visible F]

def doublePosition (F : List Gate) :=
  ∃ K, twoOdd F K ∧ ∃ u v, missingPlane F K u v

def alternatives76 (F : List Gate) :=
   (evenActive F ∧
    (profile7 F = [1,1,15,12,1,34,49] ∨
     profile7 F = [1,1,16,13,0,34,50] ∨
     (profile7 F = [2,2,15,12,0,35,50] ∧ doublePosition F))) ∨
   (¬evenActive F ∧ profile7 F = [3,1,15,12,0,35,50] ∧ OddEndpoint F)

theorem fourProfiles (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    alternatives76 F := by
  have v := clean76 p l cl
  obtain ⟨eq,r⟩ := directBoundary p l cl
  have a := v.real
  have b := v.minimum
  have d := v.count
  unfold subtotal at d
  have j := v.incomingBand
  have m := visiblePartition F
  have e := (compareRepeats F).1
  rcases r with ⟨par,t⟩|⟨par,o,u⟩
  · refine .inl ⟨par,?_⟩
    by_cases z : (F.filter aux2).length = 0
    · right
      by_cases n : effective F = 1
      · have f : ¬ ((F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12) := by
          intro small
          have := wideEven p small z n par
          omega
        left
        simp only [profile7,List.cons.injEq,and_true];omega
      have h : effective F = 2 := by omega
      have sp : quietAux F := fun g m => by have := List.length_pos_of_mem m;omega
      right
      refine ⟨?_,twoOddPlane p (quietExitsAux p sp (by omega)) (by omega) z h⟩
      simp only [profile7,List.cons.injEq,and_true];omega
    left
    simp only [profile7,List.cons.injEq,and_true];omega
  refine .inr ⟨par,?_,o⟩
  have := o.reads
  have := o.repeats
  have := v.slack par
  simp only [profile7,List.cons.injEq,and_true];omega

/-- Structure required of an actual size-76 program with three clean
routes. These profiles are necessary conditions, with no feasibility claim. -/
structure FourBoundary (F : List Gate) : Prop extends Clean76Counts F where
  exactTotal : visible F + (F.filter aux2).length = 50
  alternatives : alternatives76 F
  top : 17 ≤ over F + (F.filter incoming).length + (F.filter aux2).length

theorem fourBoundary (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    FourBoundary F :=
  ⟨clean76 p l cl,(directBoundary p l cl).1,fourProfiles p l cl,clean17 p l cl⟩

end
end MC.Cut.Strip.Fold.Triad.Exterior
