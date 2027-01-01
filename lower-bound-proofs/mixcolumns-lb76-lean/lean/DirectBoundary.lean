import FocusedPrice
import UniqueHeat
import Barrier11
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

/-- The repeated key need only be unique after agreement on stripes
1, 2, 4. Additional occurrences agreeing on those coordinates are allowed. -/
theorem wideSavings (p : Valid F)
    (num : (F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12)
    (z : (F.filter aux2).length = 0) (n : effective F = 1) :
    (∃ K, Concentrated F K) ∧
    ∃ G, Valid G ∧ (G.filter Triple.live).length + 4 ≤
      (F.filter Triple.live).length + (F.filter richGate).length + over F ∧
      (G.filter charged).length + 3 ≤ (F.filter charged).length := by
  have sp : quietAux F := fun g m => by have := List.length_pos_of_mem m;omega
  have out := quietExitsAux p sp (by omega)
  have u8 : direct F := uniqueHeat p out num z
  obtain ⟨K,a⟩ := concentrateDirect p out u8 n
  obtain ⟨x,mx,y,my,e,q,ne⟩ := a.pair
  obtain ⟨c,b,r⟩ := savingsDirect p out u8 (heatBound p out num z) n a
  obtain ⟨G,v,k,j⟩ := simultaneousSlack p b a.through a.live mx my e q ne r
  exact ⟨⟨K,a⟩,G,v,by omega,j⟩

theorem widePrice (p : Valid F)
    (num : (F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12)
    (z : (F.filter aux2).length = 0) (n : effective F = 1) :
    35 ≤ (F.filter charged).length ∧
    30 ≤ (F.filter Triple.live).length + (F.filter richGate).length + over F ∧
    ((F.filter charged).length ≤ 35 →
      31 ≤ (F.filter Triple.live).length + (F.filter richGate).length + over F) := by
  obtain ⟨G,v,k,j⟩ := (wideSavings p num z n).2
  have := charge32 v
  have := TwoGap.joint26 v
  refine ⟨by omega,by omega,?_⟩
  intro s
  have := (equality32 v (by omega)).2
  have := split_charge G
  omega

/-- The odd branch requires a physical program and an auxiliary
projected program simultaneously attaining several equalities. -/
structure OddEndpoint (F : List Gate) : Prop extends OddClean76 F where
  reads : (F.filter incoming).length = 15
  repeats : over F = 3 ∧ effective F = 1
  concentrate : ∃ K, Concentrated F K
  smaller : ∃ G, Valid G ∧ (G.filter charged).length = 32 ∧
      (G.filter Triple.live).length = 27 ∧ (G.filter Triple.helper).length = 11 ∧
      (G.filter Seventh.highOnly).length = 5 ∧ (Barrier G 0 3 ∨ Barrier G 3 0)

theorem oddEndpoint (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7])
    (o : ¬evenActive F) : OddEndpoint F := by
  have v := clean76 p l cl
  have w := oddClean76 p l cl o
  obtain ⟨n,_,_,num,_,z,_⟩ := v.slack o
  obtain ⟨a,G,t,j,k⟩ := wideSavings p (.inr num) z n
  have := w.live
  have := v.repeated
  have := v.charge
  have := v.band
  have := v.incomingBand
  have := visiblePartition F
  obtain ⟨e,h⟩ := equality32 t (by omega)
  have := split_charge G
  exact ⟨w,by omega,⟨by omega,n⟩,a,G,t,e,by omega,by omega,by omega,
    barrier11 t (by omega) (by omega)⟩

theorem directBoundary (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    visible F + (F.filter aux2).length = 50 ∧
    ((evenActive F ∧ over F + (F.filter incoming).length + (F.filter aux2).length = 17) ∨
     (¬evenActive F ∧ OddEndpoint F ∧
      over F + (F.filter incoming).length + (F.filter aux2).length = 18)) := by
  have v := clean76 p l cl
  by_cases o : evenActive F
  · have s := v.even o
    exact ⟨s.2.2,.inl ⟨o,s.1⟩⟩
  have t := oddEndpoint p l cl o
  have := v.repeated
  have := v.band
  have := t.repeats
  have := t.reads
  have j := v.lowCase
  have h : visible F + (F.filter aux2).length ≠ 49 := by
    intro m;have := j m;omega
  exact ⟨by omega,.inr ⟨o,t,by omega⟩⟩

#print axioms directBoundary
end
end MC.Cut.Strip.Fold.Triad.Exterior
