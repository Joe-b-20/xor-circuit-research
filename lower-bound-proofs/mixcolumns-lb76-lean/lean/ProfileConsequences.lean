import ProfileFast

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Exterior ShortCover
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate}

theorem exactRepeats (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    effective F = over F ∧ over F ≤ 1 := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have t := tightPlan ok l s
  have h := t.pure
  have r := (compareRepeats F).1
  by_cases z : over F = 0
  · omega
  have c := planProfiles ok l s
  have a : (F.filter Seventh.incoming).length = 15 ∧ (noisyCodes F).length = 0 := by
    simp only [profile,profiles,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at c
    rcases c with v|v|v|v|v|v|v|v|v|v|v|v|v <;> omega
  have q : F.filter TwoHoles.aux2 = F.filter pure2 := by
    apply List.filter_congr
    intro g m
    by_cases x : TwoHoles.aux2 g
    case neg => simp [pure2,x]
    by_cases e : seeAt 2 (val g) = val g
    · simp [pure2,e]
    obtain ⟨w,h⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp x).1
    have v : seeAt 2 (val g) ≠ 0 := by
      rw [seeAt,show Lens.window 2 = TwoHoles.in12 by decide];exact bne_iff_ne.mp h
    obtain ⟨k,i,_⟩ := LowFacts.mixedWire p (List.mem_append_left _ (List.mem_map_of_mem m)) w e v
    have := List.length_pos_of_mem i
    have n := a.2
    rw [noisyCodes,List.length_map] at n
    omega
  by_cases u : effective F = 0
  · have v := (effectiveOrFifteen p u).2
    rw [q] at v
    omega
  omega

theorem stageShape (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    2 ≤ Joint.paid F 4 ∧ 2 ≤ Joint.paid F 5 ∧ 2 ≤ Joint.paid F 6 ∧
    (Joint.paid F 4 ≥ 3 ∧ Joint.paid F 5 ≥ 3 ∨
      Joint.paid F 4 ≥ 3 ∧ Joint.paid F 6 ≥ 3 ∨ Joint.paid F 5 ≥ 3 ∧ Joint.paid F 6 ≥ 3) ∧
    ((direct F).length = 0 →
      (Joint.paid F 4,Joint.paid F 5,Joint.paid F 6) ∈ [(3,3,2),(3,2,3),(2,3,3)]) := by
  have z := tightPlan ok l s
  have k := z.stage
  have f := z.feed
  obtain ⟨P,rfl,p,t⟩ := s
  have h := Nat.le_of_eq t
  obtain ⟨_,_,a,b,_,_,_,_,w,_⟩ := Bundle.Stage.paidFacts p h
  have c := (w f).1
  obtain ⟨_,_,_,_,u⟩ := Bundle.Stage.paidGains p h
  have pay (i : Nat) (q : i ∈ positions) :
      Bundle.Stage.gain P i ≤ 2 ∧
      (Bundle.Stage.gain P i = 2 → 3 ≤ Joint.paid P.root i) := by
    obtain ⟨_,r,y,_⟩ := Bundle.Stage.gainBound p q
    exact ⟨r,fun e => (Bundle.Stage.charge p q).2.1 (y.mp e)⟩
  have := pay 4 (by decide);have := pay 5 (by decide);have := pay 6 (by decide)
  refine ⟨a,b,c,by omega,?_⟩
  intro e
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
