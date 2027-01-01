import SecondForms
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
theorem twoHoles (p : Valid F) (l : Joint.paid F 1 ≤ 2) :
    ∃ a ∈ primary (col 2), ∃ b ∈ primary (col 2), a ≠ b ∧ hole F a ∧ hole F b ∧ hole F (a ^^^ b) := by
  have t : ∀ d : Dict, MC.Cut.cost d ≤ 2 →
    (primary (col 2)).any (fun a => (primary (col 2)).any (fun b => decide (a ≠ b ∧
      ¬MC.Cut.inside (nib 1 (a &&& stripe 1)) d ∧
      ¬MC.Cut.inside (nib 1 (b &&& stripe 1)) d ∧
      ¬MC.Cut.inside (nib 1 ((a ^^^ b) &&& stripe 1)) d))) = true := by native_decide
  simp only [List.any_eq_true, decide_eq_true_eq] at t
  obtain ⟨a,u,b,v,ne,r,s,k⟩ := t _ (Nat.le_trans (Bundle.entryPrice p.fr (i:=1) (by decide)) l)
  exact ⟨a,u,b,v,ne,fun m => r (booked 1 m),fun m => s (booked 1 m),fun m => k (booked 1 m)⟩

theorem oneHole (p : Valid F) (l : Joint.paid F 1 ≤ 3) :
    ∃ a ∈ primary (col 2), hole F a := by
  have t : ∀ d : Dict, MC.Cut.cost d ≤ 3 →
    (primary (col 2)).any (fun a => decide (¬MC.Cut.inside (nib 1 (a &&& stripe 1)) d)) = true := by native_decide
  simp only [List.any_eq_true, decide_eq_true_eq] at t
  obtain ⟨a,u,r⟩ := t _ (Nat.le_trans (Bundle.entryPrice p.fr (i:=1) (by decide)) l)
  exact ⟨a,u,fun m => r (booked 1 m)⟩

end
end MC.Cut.Strip.Fold.Triad.TwoHoles
