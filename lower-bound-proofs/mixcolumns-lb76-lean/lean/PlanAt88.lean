import QuietPair96
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate}

def Plan88 (F : List Gate) : Prop :=
  ∃ P : Bundle.Plan, P.root = F ∧ Bundle.Valid P ∧ Bundle.totalCost P = 88

theorem planOfSat (s : Saturated F) : Plan88 F := by
  obtain ⟨P,h,p,t,_⟩ := s.1
  exact ⟨P,h,p,t⟩

theorem stageFour (s : Plan88 F) (eq : Joint.paid F 5 = 2) : 3 ≤ Joint.paid F 4 := by
  obtain ⟨P,rfl,t,e⟩ := s
  obtain ⟨_,_,_,_,h⟩ := Bundle.Stage.paidGains t (Nat.le_of_eq e)
  have a := (Bundle.Stage.gainBound t (i:=4) (by decide)).1
  have b := (Bundle.Stage.gainBound t (i:=5) (by decide)).1
  have d := (Bundle.Stage.gainBound t (i:=6) (by decide)).2.1
  rw [eq] at b
  unfold Bundle.Stage.allowance at a b
  simp at b
  split at a <;> first | omega | split at a <;> omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
