import StraightCover
namespace MC.Cut.Strip.Fold.Triad.Straight
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
open Three95

/-- If the rank drops and no stripe-seven value is repeated then its
three nonzero plane elements enter precisely at 2, 5, and 6. -/
def TriangleSeven (F : List Gate) : Prop :=
  ∃ X Y, X ≠ Y ∧ Fold.Band F 2 7 X ∧ Fold.Band F 5 7 Y ∧ Fold.Band F 6 7 (X ^^^ Y)

theorem Flat.dichotomy (q : Flat F) (rich : Supplied F) :
    RankFour F ∨ RepeatedSeven F ∨ TriangleSeven F := by
  by_cases h : RankFour F
  · exact .inl h
  by_cases b : RepeatedSeven F
  · exact .inr (.inl b)
  obtain ⟨X,Y,Z,bx,byy,bz⟩ := ((q.cases76 rich).resolve_left h).resolve_left b
  have xy : X ≠ Y := by rintro rfl;exact b ⟨2,5,_,by decide,bx,byy⟩
  have xz : X ≠ Z := by rintro rfl;exact b ⟨2,6,_,by decide,bx,bz⟩
  have yz : Y ≠ Z := by rintro rfl;exact b ⟨5,6,_,by decide,byy,bz⟩
  have lane {x} (a : Portals.plane X Y x) : localTo 7 x := by
    rcases a with e|e|e|e <;> rw [e]
    · simp [localTo]
    · exact bx.lane
    · exact byy.lane
    exact (Ripple.oneSpace 7).add bx.lane byy.lane
  obtain ⟨k,a,m,n⟩ := RankEdit.outside77 q.ok (by have := q.small;omega)
  have z : Z = X ^^^ Y := by
    apply Classical.byContradiction;intro ne
    apply h
    refine ⟨_,_,_,_,bandForeign q.ok bx,bandForeign q.ok byy,bandForeign q.ok bz,q.arm m,
      xy,?_,fun v => n (lane v),?_⟩
    · intro a
      rcases a with e|e|e|e
      · exact bz.ne e
      · exact xz e.symm
      · exact yz e.symm
      exact ne e
    intro y
    have v := (Ripple.oneSpace 7).add bz.lane (lane y)
    rw [show Z ^^^ (Z ^^^ signal F a) = signal F a by bv_decide] at v
    exact n v
  rw [z] at bz
  exact .inr (.inr ⟨X,Y,xy,bx,byy,bz⟩)

/-- The extra restrictions proved here apply directly to a physical
circuit, without any assumption on the layout of its XOR gates. -/
def Boundary (F : List Gate) :=
  Flat F ∧ (affected F).length = 4 ∧ Saturated F ∧
  (RankFour F ∨ RepeatedSeven F ∨ TriangleSeven F) ∧
  (¬UsesSeven F → ∀ x y z, ∃ m, Foreign F m ∧ m ∉ cube x y z)

theorem route96 (ok : Computes F) (l : F.length ≤ 76) (r : routedCost F = 96) :
    ((affected F).length = 3 ∧ (branchBlocks F).length ≤ 1 ∧ ¬Saturated F ∧
      ((0 ∈ affected F ∧ 3 ∉ affected F) ∨ (0 ∉ affected F ∧ 3 ∈ affected F))) ∨
    Boundary F := by
  rcases Core.routeFork ok l r with g | ⟨n,b,s⟩
  · exact .inl g
  have p : Routes.Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  obtain ⟨Q,e,v,u,_⟩ := s.1
  have q : Flat F := ⟨p,l,b⟩
  exact .inr ⟨q,n,s,q.dichotomy (supplyAt88 p v e (by omega)),q.noThree⟩

#print axioms route96
end
end MC.Cut.Strip.Fold.Triad.Straight
