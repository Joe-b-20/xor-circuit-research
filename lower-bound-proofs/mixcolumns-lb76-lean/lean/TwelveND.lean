import ResetBudget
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
open Triple (ext)
open Physical TwoHoles
open MC.Innovations (sums)
noncomputable section

theorem twelveIndependent (p : Valid F) (ex : 0 < (exits2 F).length)
    (s : (F.filter extEntry).length = 12) : (sums (sources124 F)).Nodup := by
  obtain ⟨W,l,n,i⟩ := twelveFamily p ex
  have le : (sums (sources124 F)).length ≤ (sums W).length := by
    rw [Innovations.sumsize,Innovations.sumsize,l,sources124,List.length_map,s]
    exact Nat.le_refl _
  exact (Footprint.permOfLen n i le).nodup n

theorem twelveND (p : Valid F) (ex : 0 < (exits2 F).length)
    (s : (F.filter extEntry).length = 12) : ((F.filter extEntry).map edge).Nodup := by
  have nd : (((F.filter extEntry).map edge).map ext).Nodup := by
    rw [List.map_map]
    exact srcND (twelveIndependent p ex s)
  exact (List.pairwise_map.mp nd).imp (fun h e => h (congrArg ext e))

theorem cap77 (p : Valid F) (cl : Clean F [5,6,7]) (l : F.length ≤ 77) :
    (0 < (exits2 F).length ∧ 12 ≤ (F.filter extEntry).length ∧
       excess (collapse (resetRoots F)) + TwoHoles.full F +
        ((F.filter extEntry).length - 12) ≤ 3) ∨
    (F.length = 77 ∧ (exits2 F).length = 0 ∧ (F.filter extEntry).length = 11 ∧
      (TwoHoles.bank F).length = 4 ∧ Joint.paid F 4 = 0 ∧
      excess (collapse (resetRoots F)) = 0 ∧
      (F.filter Triple.helper).length = 10) := by
  have b := resetBudget p cl
  by_cases h : 0 < (exits2 F).length
  · have a := twelve124 p h
    exact .inl ⟨h,a,by omega⟩
  have q := arbitraryClean p cl
  have a := eleven124 p.ok
  have i := exitsPlusBank p cl
  have u := fees124 F
  have r := TwoGap.jointTen p
  have := Triple.sixteen p
  have := Triple.extraCost F
  have id : (TwoHoles.bank F).length = Joint.paid F 1 + Joint.paid F 2 + (TwoHoles.spare F).length := by
    unfold TwoHoles.bank Joint.paid
    simp only [List.length_map,List.length_append]
  unfold LastPressure.pressure at q
  unfold TwoHoles.fees at u
  unfold TwoHoles.full at b
  right
  split at q <;> omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
