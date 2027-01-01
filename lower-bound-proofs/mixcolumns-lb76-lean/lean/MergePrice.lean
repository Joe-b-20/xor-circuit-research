import MergeReset
import TwelveND
import ReadSixteen
import OutsideFour
import Direct124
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
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
noncomputable section

theorem existsExit (out : primary (col 2) ⊆ (exits2 F).map val) :
    0 < (exits2 F).length := by
  obtain ⟨g,m,_⟩ := List.mem_map.mp (out (show row 2 ∈ primary (col 2) by decide))
  exact List.length_pos_of_mem m

theorem expandReset (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = selected F) (e : early F L) (k : recorded L U) :
    ∃ T V, early F T ∧ T.map Prod.fst ⊆ V ++ U ∧
      (∀ i, TwoHoles.reads (atBit T i) = TwoHoles.reads (atBit L i)) ∧
      12 + (readMisses T (V ++ U)).length + (pastRows T).length + V.length ≤
        (F.filter extEntry).length + (F.filter aux2).length ∧
      V.length ≤ (F.filter aux2).length ∧
      ((F.filter extEntry).length = 12 → (F.filter aux2).length ≤ 1 → V.length = 0) := by
  have w : TwoHoles.available F L := by
    intro a m
    have y : a.2 ∈ selected F := by rw [←eq];exact List.mem_map_of_mem m
    obtain ⟨g,i,j⟩ := List.mem_map.mp y
    obtain ⟨n,t⟩ := List.mem_filter.mp i
    have q : incoming g := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
    obtain ⟨s,u⟩ := labelQuiet p (x:=a.2) (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨n,q⟩,j⟩)
    exact ⟨u,.inl s⟩
  obtain ⟨T,V,W,E,K,Q,Z,Y,H,N,R⟩ := expandAux p sp (List.Subset.refl F) p.ok.1 w e k
    (rawPrior124 p out eq)
  rw [eq] at Y R
  have size := congrArg List.length eq
  rw [selected,List.length_map,List.length_map] at size
  have a := fourOutside p W Y
  have b := allAxes (pureIn W)
  have c := elems T
  have d := coveredReadLower (priorPure H) K
  exact ⟨T,V,E,K,sameReads Q,by omega,N,fun num => R (twelveND p (existsExit out) num)⟩

theorem auxBound (p : Valid F) (cl : Clean F [5,6,7]) :
    (F.filter aux2).length + (if Joint.paid F 4 = 0 then 0 else 1) ≤ full F := by
  have t := auxCount p cl
  unfold TwoHoles.bank at t
  unfold full Joint.paid
  simp only [List.length_map,List.length_append] at t
  omega

/-- Repeated roots are charged both as physical gates and by the
number of input coordinates their combined displacement must change. -/
theorem resetPrice (p : Valid F) (cl : Clean F [5,6,7]) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ D : List (Nib × Mask), D.length = resets F ∧ (∀ a ∈ D, link (resetRoots F) a.2) ∧
      15 ≤ (F.filter extEntry).length + (F.filter aux2).length + (changes D).length ∧
      77 + resets F + (full F - (F.filter aux2).length) ≤ F.length + (changes D).length := by
  obtain ⟨L,D,U,q,e,j,r,w,_,u,k,_⟩ := resetRead p out
  obtain ⟨T,V,y,_,b,z,_⟩ := expandReset p sp out q e k
  have := correctionCost (D:=D) y u V (fun i mi => (b i).trans (w i mi))
  have t := resetBudget p cl
  have m := auxBound p cl
  unfold resets at *
  exact ⟨D,j,r,by omega,by omega⟩

theorem originalPrice (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ D : List (Nib × Mask), D.length = effective F ∧ (∀ a ∈ D, link (base F) a.2) ∧
      18 ≤ (F.filter incoming).length + (F.filter aux2).length + (changes D).length := by
  obtain ⟨L,D,U,q,e,j,r,w,_,u,k,_⟩ := compressedRead p out
  obtain ⟨T,V,y,_,b,z,_⟩ := expandedReads p sp out q e k
  have := correctionCost (D:=D) y u V (fun i mi => (b i).trans (w i mi))
  exact ⟨D,j,r,by omega⟩

theorem noChanges : changes [] = [] := by native_decide

theorem repeated76 (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) (sp : quietAux F) :
    1 ≤ resets F ∧ resets F + full F + ((F.filter extEntry).length - 12) ≤ 2 ∧
    12 ≤ (F.filter extEntry).length ∧
    ∃ D : List (Nib × Mask), D.length = resets F ∧ (∀ a ∈ D, link (resetRoots F) a.2) ∧
      1 + resets F + (full F - (F.filter aux2).length) ≤ (changes D).length := by
  obtain ⟨h,_,z⟩ := cap76 p cl l
  have c := auxBound p cl
  change resets F + _ + _ ≤ 2 at h
  obtain ⟨D,j,r,_,w⟩ := resetPrice p cl sp (quietExitsAux p sp (by omega))
  refine ⟨?_,h,z,D,j,r,by omega⟩
  apply Nat.le_of_not_gt
  intro t
  rw [List.length_eq_zero_iff.mp (show D.length = 0 by omega),noChanges,List.length_nil] at w
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
