import StageFloor
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}
/-- Toll at a low-cost entry, allowing for the final step price. -/
theorem headStep (p : Valid F) :
    2 + late F 7 ≤ leftSide F + late F 2 := by
  have t : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  unfold leftSide
  have a : late F 7 ≤ toll F 0 := by
    have h := (ordinaryCost p (i:=0) (by decide) (by decide)).1
    rw [show prev 0 = 7 by decide,restPrice,if_pos (by decide)] at h
    have := (tables (W F 7)).2.1;omega
  by_cases low : delta F 1 = 0
  · have := leftBill p (by omega) (.inl low);unfold late at *;omega
  by_cases cheap : toll F 2 + Joint.margin F.root 1 + late F 2 = 0
  · have near1 : near F 1 := freeStep p (i:=2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by rw [show prev 2 = 1 by decide];omega)
      (by unfold late at cheap;omega)
    by_cases low1 : delta F 1 = 1
    · have := leftBill p (by omega) (.inr near1);unfold late at *;omega
    omega
  omega

/-- Tight offers are automatically funded when position three leaves
    no unused room beyond its predecessor's step price. -/
theorem paidMiddle (p : Valid F) (tight : toll F 3 = late F 2)
    (offer : delta F 4 ≤ 1 ∨ delta F 4 = 2 ∧ near F 4) : Funded F := by
  have len : (circuit3 F).length = 13 := by
    have := len3 p;have := (basicBill p).1;unfold late at tight;omega
  obtain ⟨w,o⟩ := run3 p
  exact Supply.forcePay w o (basic3 p) len List.mem_cons_self (getOffer p offer)

theorem midStep (p : Valid F) :
    2 + late F 2 ≤ toll F 3 + delta F 4 ∧
    (near F 4 → late F 7 = 0 → 3 + late F 2 ≤ toll F 3 + delta F 4) := by
  have t : late F 2 ≤ toll F 3 := (basicBill p).2
  by_cases f : Funded F
  · obtain ⟨a,b,_⟩ := mid p f
    exact ⟨a,fun _ => b⟩
  have n : delta F 4 ≠ 0 := fun q => f (automatic p (.inl q))
  have s : 2 + late F 2 ≤ toll F 3 + delta F 4 := by
    by_cases e : toll F 3 = late F 2
    · have k : ¬delta F 4 ≤ 1 := fun u => f (paidMiddle p e (.inl u));omega
    omega
  refine ⟨s,?_⟩
  intro four _
  have m : delta F 4 ≠ 1 := fun q => f (automatic p (.inr ⟨q,four⟩))
  by_cases e : toll F 3 = late F 2
  · have k : delta F 4 ≠ 2 := fun u => f (paidMiddle p e (.inr ⟨u,four⟩));omega
  omega

theorem lastPair (p : Valid F) :
    2 + late F 6 ≤ toll F 7 + Joint.paid F.root 6 + late F 7 := by
  have h := (ordinaryCost p (i:=7) (by decide) (by decide)).1
  rw [show prev 7 = 6 by decide,restPrice,if_neg (by decide)] at h
  have c : X endB (W F 6) ≤ cost (W F 6) :=
    (show ∀ d : Dict, X endB d ≤ cost d by native_decide) _
  have d : cost (W F 6) ≤ Joint.paid F.root 6 := entryPrice p.fr (by decide)
  omega

theorem lastSingle (p : Valid F) :
    3 + late F 2 ≤ toll F 3 + delta F 4 + Joint.margin F.root 4 + toll F 5 + late F 5 + late F 7 := by
  obtain ⟨a,b⟩ := midStep p
  by_cases z : Joint.margin F.root 4 + toll F 5 + late F 5 + late F 7 = 0
  · have h : near F 4 := freeStep p (i:=5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by rw [show prev 5 = 4 by decide];omega)
      (by unfold late at z;omega)
    have := b h (by omega);omega
  omega

theorem replace (_p : Valid F) (_m : i ∈ positions) (a : ¬dropHigh i) (b : ¬freePos i)
    (c : ¬freePos (prev i)) (u : billAt i = 14) :
    size F i + Joint.paid F.root i + late F (prev i) ≤ 10 + toll F i + late F i := by
  rw [toll,Joint.margin,Joint.fee,delta,feeAt,if_neg a,if_neg b,if_neg c,u]
  unfold late W;omega

theorem five (p : Valid F) :
    size F 5 + Joint.paid F.root 5 + late F 4 ≤ 10 + toll F 5 + late F 5 :=
  replace p (i:=5) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem six (p : Valid F) :
    size F 6 + Joint.paid F.root 6 + late F 5 ≤ 10 + toll F 6 + late F 6 :=
  replace p (i:=6) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem seven (p : Valid F) :
    size F 7 + Joint.paid F.root 7 + late F 6 ≤ 10 + toll F 7 + late F 7 :=
  replace p (i:=7) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem group56 (p : Valid F) :
    69 + Joint.paid F.root 5 + Joint.margin F.root 4 + late F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 7 := by
  have s := splitBound p
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at s
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rightSide] at s
  have e : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have a := five p;have b := six p;have c := headStep p
  have d := (midStep p).1;have g := lastPair p;omega

theorem group67 (p : Valid F) :
    68 + Joint.paid F.root 6 + (Joint.paid F.root 7 - late F 7) ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 5 := by
  have s := splitBound p
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at s
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rightSide] at s
  have e : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have a := six p;have b := seven p;have c := headStep p
  have g := lastSingle p
  have c7 : late F 7 ≤ cost (W F 7) := (show ∀ d : Dict, L Kind.step d ≤ cost d by native_decide) _
  have u : cost (W F 7) ≤ Joint.paid F.root 7 := entryPrice p.fr (by decide)
  omega

theorem adjacent56 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 7 + 15 ≤
      F.root.length + Joint.paid F.root 5) : 84 ≤ F.root.length := by
  have := group56 p;omega

theorem adjacent67 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 5 + 15 ≤
      F.root.length + Joint.paid F.root 6) : 83 ≤ F.root.length := by
  have := group67 p;omega

end
end MC.Cut.Strip.Bundle.Stage
