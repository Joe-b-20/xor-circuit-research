import SpanPhysical
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
/-- All conclusions apply to one fresh representative. -/
structure Obstruction (F : List Gate) : Prop where
  old : Bridge.Obstruction F
  valid : Valid F
  twin : Twin F → 77 ≤ F.length
  seven : Seven F → routedCost F ≤ 93 → 77 ≤ F.length
  exact77 : Seven F → F.length ≤ 77 → routedCost F ≤ 93 →
    ∀ ρ, Edit F ρ → routedCost F = 93 ∧ ((∀ i ∈ affected F, i = 2 ∨ i = 6) ∧
      ((EndPair F ρ ∧ Forked F 6 ∧ ¬Forked F 2) ∨ (EndTri F ρ ∧ ¬Forked F 6)))
  low : F.length ≤ 76 → 94 ≤ routedCost F ∨
    (routedCost F = 93 ∧ ∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (signal F a))
  boundary : F.length ≤ 76 → routedCost F ≤ 93 →
    Independent3 F ∨ ((∃ X Y w, Cross F X Y w) ∧ Remaining F)
  rank : F.length ≤ 76 → Independent3 F ∨ ∃ X Y w, Cross F X Y w ∧
    (∀ x, Foreign F x → x = X ∨ x = Y) ∧ (Readers F X Y).length ≤ 4 ∧
      ∀ r, ∀ a ∈ arrivals F r, a.2 ∈ Readers F X Y
  single : ∀ t X Y, t ∈ positions → OneStripe F t → InPlane F X Y →
    (if t = 7 then 77 else 80) ≤ F.length
  plane7 : ∀ X Y, localTo 7 X → localTo 7 Y → InPlane F X Y → 77 ≤ F.length
  high : Seven F → F.length ≤ 76 →
    94 ≤ routedCost F ∧ 18 + Routes.absent F ≤ repeats F ∧ Independent3 F ∧
    ∃ r t w, ∃ a ∈ arrivals F r, ∃ b ∈ arrivals F t, ∃ c ∈ arrivals F w,
      signal F a ≠ signal F b ∧ ¬plane (signal F a) (signal F b) (signal F c)

theorem strengthen (o : Bridge.Obstruction F) : Obstruction F := by
  have p := o.old.old.old.old.base.base.old.old.1.old.old.valid
  refine ⟨o,p,twin77 p,floor77 p,fun q l c _ e => classify93 p q l c e,
    escape p,reduced93 p,physical76 p,fun _ _ _ => anyStripe p,fun _ _ => stripePlane77 p,?_⟩
  intro q l
  obtain ⟨n,r,_⟩ := allCapacity p q l
  exact ⟨n,r,rankThree p l q,threeEntries p l q⟩

theorem reduction88 (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Obstruction F := by
  obtain ⟨F,w,y⟩ := Bridge.reduction88 h l
  exact ⟨F,w,strengthen y⟩

theorem frontier76 (h : Computes G) (l : G.length ≤ 76) :
    ∃ F, F.length = 76 ∧ Obstruction F ∧
      (Independent3 F ∨ ∃ X Y w, Cross F X Y w ∧
        (∀ x, Foreign F x → x = X ∨ x = Y) ∧ (Readers F X Y).length ≤ 4 ∧
        ∀ r, ∀ a ∈ arrivals F r, a.2 ∈ Readers F X Y) ∧
      ((94 ≤ routedCost F ∧ 18 + Routes.absent F ≤ repeats F) ∨
       (routedCost F = 93 ∧ 17 + Routes.absent F ≤ repeats F ∧ ¬Seven F ∧
        (Independent3 F ∨ ((∃ X Y w, Cross F X Y w) ∧ Remaining F)))) := by
  obtain ⟨F,w,y⟩ := reduction88 h (by omega)
  have a := MC.unrestricted76 y.valid.ok
  have := Routes.balance F
  refine ⟨F,by omega,y,y.rank (by omega),?_⟩
  rcases y.low (by omega) with d|⟨d,r,g,k,n⟩
  · exact .inl ⟨d,by omega⟩
  exact .inr ⟨d,by omega,fun q => n (q _ _ k),y.boundary (by omega) (by omega)⟩

theorem optimalIff88 : MC.Optimal88 ↔ ¬∃ F, Obstruction F := by
  rw [Bridge.optimalIff88]
  constructor
  · rintro h ⟨F,y⟩
    exact h ⟨F,y.old⟩
  rintro h ⟨F,y⟩
  exact h ⟨F,strengthen y⟩
end SpanX

end
end MC.Cut.Strip.Fold
