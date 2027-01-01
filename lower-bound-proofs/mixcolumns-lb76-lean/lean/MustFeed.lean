import MixedPrice
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate}

theorem stageLight (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    ¬(3 ≤ Joint.paid F 1 ∧ 3 ≤ Joint.paid F 2) := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  rintro ⟨a,d⟩
  have j := branchPrice p s
  have c : 33 ≤ (F.filter charged).length := by
    obtain ⟨P,rfl,t,e⟩ := s
    exact paidSeven33 p (Bundle.Stage.paidFacts t (Nat.le_of_eq e)).2.2.2.2.2.1
  have b : 4 ∉ Exterior.boundary F := by
    intro m;rw [if_pos (List.contains_iff_mem.mpr m)] at j;omega
  have h := mixedTwice p b a d (by omega)
  have := ShortCover.twoMixedPrice p s h
  have := generalBranchBill p
  have := visiblePartition F
  have := (Exterior.table p.ok).2
  omega

/-- Every cost-88 plan at physical size 76 must feed the seventh dictionary. -/
theorem mustFeed (ok : Computes F) (l : F.length ≤ 76) :
    Zones.feeds (MC.Cut.book 7 (stage F)) ∨ ¬ Plan88 F := by
  by_cases k : Zones.feeds (MC.Cut.book 7 (stage F))
  · exact .inl k
  right
  intro s
  have z := stageLight ok l s
  obtain ⟨P,rfl,t,e⟩ := s
  exact z ((Bundle.Stage.paidFacts t (Nat.le_of_eq e)).2.2.2.2.2.2.2.2.2 k)

theorem forceFeed (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    Zones.feeds (MC.Cut.book 7 (stage F)) ∧
    34 + over F ≤ (F.filter charged).length ∧
    (F.filter pure2).length + over F + (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ 5 ∧
    Joint.paid F 1 + Joint.paid F 2 + over F + (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ 5 := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have f := (mustFeed ok l).resolve_right (fun h => h s)
  have a := stageFeed34 p f
  have b := branchPrice p s
  exact ⟨f,a,by omega,by omega⟩

#print axioms forceFeed
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
