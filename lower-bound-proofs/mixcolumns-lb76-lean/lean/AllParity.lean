import ResetAll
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
open Triple (act)
open Physical TwoHoles TwoGap
open Seventh (highOnly)
noncomputable section

theorem allList (p : Valid F) (cl : Clean F [5,6,7]) {V : Word} (n : V.Nodup)
    (h : V ⊆ (base F).map key) (a : ∀ y ∈ V, act y) :
    28 + V.length + excess (collapse (base F)) + (F.filter allExt).length + (F.filter aux2).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  have b := arbitraryClean p cl
  have u := resetFees F
  have w := liftedList [] n h a
  simp only [List.nil_append,List.filter_nil,List.length_nil,Nat.add_zero] at w
  have e := allExtCount F
  have r := countHighReset F
  have d := bankHighReset p cl
  unfold LastPressure.pressure at b
  unfold TwoHoles.fees at u
  omega

theorem allParity (p : Valid F) (cl : Clean F [5,6,7])
    (sat : F.length ≤ 62 + excess (collapse (base F)) + (F.filter allExt).length +
      (F.filter aux2).length + (if Joint.paid F 4 = 0 then 0 else 1)) :
    over F + 33 ≤ (F.filter charged).length ∧ 7 ≤ (F.filter highOnly).length ∧
    ∀ x ∈ wires F, act x → Shear.odd x = false := by
  apply active34 p
  intro V n h a
  have := allList p cl n h a
  omega

theorem allExact (p : Valid F) (cl : Clean F [5,6,7]) (ns : (TwoHoles.spare F).length = 0)
    (sat : F.length ≤ 62 + excess (collapse (base F)) + (F.filter allExt).length +
      (F.filter aux2).length + (if Joint.paid F 4 = 0 then 0 else 1)) :
    excess (collapse (base F)) = over F ∧ (F.filter incoming).length = (F.filter allExt).length + 3 ∧
    (F.filter charged).length = over F + 33 ∧ (F.filter aux2).length = (TwoHoles.bank F).length := by
  have c56 : Clean F [5,6] := fun i h => cl i ((by decide : [5,6] ⊆ [5,6,7]) h)
  have d := visibleClean p c56
  have w := Seventh.counts F
  rw [Nat.add_assoc,←split_charge] at w
  have q := resetOutside p cl ns
  have a := (allParity p cl sat).1
  have r : excess (collapse (base F)) ≤ over F := excessSub (collapse_smaller _)
  have t := allExtCount F
  have b := auxCount p cl
  have id : (TwoHoles.bank F).length = Joint.paid F 1 + Joint.paid F 2 + (TwoHoles.spare F).length := by
    unfold TwoHoles.bank Joint.paid
    simp only [List.length_map,List.length_append]
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
