import StageLast
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan}

/-- At equality in the 3467 bound, the last link forces a full basis
    on stripe six. Its three payments leave at most nine gates. -/
theorem tight3467Facts (p : Valid F) (h :
    Joint.kept F.root + size F 3 + size F 4 + size F 6 + size F 7 ≤
      48 + Joint.paid F.root 0 + Joint.paid F.root 1) :
    Joint.paid F.root 5 = 0 ∧ feeds (W F 6) ∧ Joint.paid F.root 2 ≤ 1 ∧
    size F 6 + Joint.paid F.root 5 ≤ 9 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x2 := two p
  have x5 := five p
  have x6 := six p
  have h0 := (thirdStep p).1
  have h1 := (cycleTail p).2.2
  obtain ⟨a,b⟩ := cycleTightPair p (by omega)
  have y := (charge p (i:=6) (by decide)).2.1 b
  have v := (ordinaryCost p (i:=7) (by decide) (by decide)).1
  rw [show prev 7 = 6 by decide,restPrice,if_neg (by decide)] at v
  have g := (tables (W F 6)).2.1
  exact ⟨a,b,middleTight p (by omega),by omega⟩

theorem tight3467 (p : Valid F) (h :
    Joint.kept F.root + size F 3 + size F 4 + size F 6 + size F 7 ≤
      48 + Joint.paid F.root 0 + Joint.paid F.root 1) :
    size F 6 + Joint.paid F.root 5 ≤ 9 :=
  (tight3467Facts p h).2.2.2

/-- The tight middle and fifth positions require a positive step price
    on stripe seven, hence at least three previous stage payments. -/
theorem tight3457Facts (p : Valid F) (h :
    Joint.kept F.root + size F 3 + size F 4 + size F 5 + size F 7 ≤
      48 + Joint.paid F.root 0 + Joint.paid F.root 1) :
    0 < late F 7 ∧ 3 ≤ Joint.paid F.root 7 ∧ near F 4 ∧ Joint.paid F.root 2 ≤ 1 ∧
    size F 7 + Joint.paid F.root 6 ≤ 9 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x2 := two p
  have x6 := six p
  have x7 := seven p
  have h0 := (thirdStep p).1
  have h1 := (cycleTail p).1
  have f : near F 4 := freeStep p (i:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by rw [show prev 5 = 4 by decide];omega)
    (by change late F 5 = 0;omega)
  have k := middleTail p 0 (fun _ _ => f)
  have y := (stepCharge p (i:=7) (by decide)).1 (by omega)
  exact ⟨by omega,by omega,f,middleTight p (by omega),by omega⟩

theorem tight3457 (p : Valid F) (h :
    Joint.kept F.root + size F 3 + size F 4 + size F 5 + size F 7 ≤
      48 + Joint.paid F.root 0 + Joint.paid F.root 1) :
    size F 7 + Joint.paid F.root 6 ≤ 9 :=
  (tight3457Facts p h).2.2.2.2

end
end MC.Cut.Strip.Bundle.Stage
