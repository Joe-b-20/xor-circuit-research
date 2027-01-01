import FifthForms
namespace MC.Cut.Strip.Fold.Triad.Fifth
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
theorem twoHoles (p : Valid F) (l : Joint.paid F 4 ≤ 2) :
    ∃ a ∈ primary (col 5), ∃ b ∈ primary (col 5), a ≠ b ∧ hole F a ∧ hole F b ∧ hole F (a ^^^ b) := by
  have t : ∀ d : Dict, MC.Cut.cost d ≤ 2 →
    (primary (col 5)).any (fun a => (primary (col 5)).any (fun b => decide (a ≠ b ∧
      ¬MC.Cut.inside (nib 4 (a &&& stripe 4)) d ∧
      ¬MC.Cut.inside (nib 4 (b &&& stripe 4)) d ∧
      ¬MC.Cut.inside (nib 4 ((a ^^^ b) &&& stripe 4)) d))) = true := by native_decide
  simp only [List.any_eq_true, decide_eq_true_eq] at t
  obtain ⟨a,u,b,v,ne,r,s,k⟩ := t _ (Nat.le_trans (Bundle.entryPrice p.fr (i:=4) (by decide)) l)
  exact ⟨a,u,b,v,ne,fun m => r (booked 4 m),fun m => s (booked 4 m),fun m => k (booked 4 m)⟩

theorem oneHole (p : Valid F) (l : Joint.paid F 4 ≤ 3) :
    ∃ a ∈ primary (col 5), hole F a := by
  have t : ∀ d : Dict, MC.Cut.cost d ≤ 3 →
    (primary (col 5)).any (fun a => decide (¬MC.Cut.inside (nib 4 (a &&& stripe 4)) d)) = true := by native_decide
  simp only [List.any_eq_true, decide_eq_true_eq] at t
  obtain ⟨a,u,r⟩ := t _ (Nat.le_trans (Bundle.entryPrice p.fr (i:=4) (by decide)) l)
  exact ⟨a,u,fun m => r (booked 4 m)⟩

end
end MC.Cut.Strip.Fold.Triad.Fifth
