import OrdinaryCut
import StageSingle
import HeadVerified
import HeadProject
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

theorem boosted {P : Bundle.Plan} (p : Bundle.Valid P) : Bundle.Stage.HeadBound P := by
  intro z d
  apply Nat.le_of_not_gt;intro b
  obtain ⟨D,m,H,k,q⟩ := MC.Head.shortHead p d z (by omega)
  have := MC.Head.lower D m H q
  omega

/-- The two unbroken paired blocks require at least fifty gates outside
    stripes five and six. This counts the two groups on both sides of
    the bit-7 feedback as one joint inequality. -/
theorem fourClean (p : Valid F) (h : affected F ⊆ [2,5,6,7]) :
    54 + (F.filter (activePair 5 6)).length + Joint.margin F 1 +
        Bundle.Stage.late (plan F) 1 + Joint.margin F 4 + Bundle.Stage.late (plan F) 4 ≤ F.length := by
  have s : [0,1,3,4] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[2])
    (by decide) (by native_decide) (by decide) 5 6 (by native_decide) (by native_decide)
  have q := Bundle.Stage.group2567Strong (validPlan p) (boosted (validPlan p))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 5),Nat.add_zero] at b
  change 50 + Joint.paid F 5 + Joint.paid F 6 + Joint.margin F 1 + _ + Joint.margin F 4 + _ ≤
    kept F + _ + _ + _ + _ at q
  omega

theorem ordinary79 (p : Valid F) (h : affected F ⊆ [2,5,6,7]) : 79 ≤ F.length := by
  have := fourClean p h
  have := Multi.twentyFive p
  omega

theorem mustCross (p : Valid F) (h : F.length ≤ 78) : 0 ∈ affected F ∨ 3 ∈ affected F := by
  by_cases a : 0 ∈ affected F
  · exact .inl a
  right;apply Classical.byContradiction;intro b
  have := ordinary79 p (unpaired F a b)
  omega

theorem loneTwo (p : Valid F) (h : affected F ⊆ [2]) : 82 ≤ F.length := by
  have s : [0,1,3,4,5,6,7] ⊆ positions := by decide
  have b := additional p s (by decide) (cleanOf F s h (by decide)) (D:=[2])
    (by decide) (by native_decide) (by decide)
  have l := planSize F [0,1,3,4,5,6,7]
  have q := Bundle.Stage.group2Extra (validPlan p)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    Nat.add_zero] at b l
  change 78 + Joint.margin F 1 + _ ≤ kept F + _ + _ + _ + _ + _ + _ + _ at q
  omega

theorem tight79 (p : Valid F) (h : affected F ⊆ [2,5,6,7]) (n : F.length = 79) :
    2 ∈ affected F ∧
      (F.filter (Multi.both 5)).length = 18 ∧ (F.filter (Multi.joining F 5)).length = 7 ∧
      Joint.margin F 1 = 0 ∧ Bundle.Stage.late (plan F) 1 = 0 ∧
      Joint.margin F 4 = 0 ∧ Bundle.Stage.late (plan F) 4 = 0 := by
  have q := fourClean p h
  have a := Multi.firstCost (i:=5) p.ok (by decide)
  have z := Multi.joins (i:=5) p (by decide)
  rw [show Multi.need 5 = 18 by decide] at a
  rw [show Multi.rank 5 = 7 by decide] at z
  have y := Multi.separated F 5
  rw [Multi.pair_eq,show (5+1)%8 = 6 by decide] at y
  exact ⟨forcedTwo p h (by omega),by omega,by omega,by omega,by omega,by omega,by omega⟩

#print axioms mustCross
#print axioms tight79
end
end MC.Cut.Strip.Fold.Triad.Physical
