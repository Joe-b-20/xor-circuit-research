import JointBoth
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
open TwoHoles Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
noncomputable section

theorem costsIfStable (ok : Computes F) (n : stable F) :
    18 ≤ (F.filter Seventh.incoming).length + (F.filter aux2).length ∧
    49 + over F ≤ visible F + (F.filter aux2).length ∧
    ((F.filter Triple.helper).length ≤ 10 → 51 + over F ≤ visible F + (F.filter aux2).length) := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have p : Valid G := ⟨h,c⟩
  have l := (s.filter Seventh.incoming).length_le
  have a := (s.filter aux2).length_le
  have j : 18 ≤ (F.filter Seventh.incoming).length + (F.filter aux2).length := by
    apply Nat.le_of_not_gt;intro low
    have e := twoExits p (smallAux p (by omega))
    have := (jointBoth p (stableSub s n) e).2
    omega
  obtain ⟨u,v⟩ := overVisible ok
  exact ⟨j,by omega,fun t => by have := v t;omega⟩

/-- The joint propagation excludes the apparent zero-repeat case of
jointEquality, including an auxiliary computed by visible cancellation. -/
theorem exactJoint (ok : Computes F)
    (low : over F + (F.filter Seventh.incoming).length + (F.filter aux2).length ≤ 16) :
    (F.filter Seventh.incoming).length = 15 ∧ effective F = 1 ∧ over F = 1 ∧
    (F.filter aux2).length = 0 ∧ primary (col 2) ⊆ (exits2 F).map val ∧
    ∃ (x : Mask) (r : Nib) (U : List Nib), link (base F) x ∧ r ∈ U ∧ Reach [] U ∧ tightRole x r U := by
  obtain ⟨a,b,c,d⟩ := jointEquality ok low
  have := (crossing ok (by omega)).2
  rcases d with ⟨e,_⟩|⟨e,f,g,h⟩
  · omega
  exact ⟨a,b.trans e,e,f,g,h⟩

theorem exactJointVisible (ok : Computes F)
    (h : visible F + (F.filter aux2).length ≤ 47 ∨
      (F.filter Triple.helper).length ≤ 10 ∧ visible F + (F.filter aux2).length ≤ 49) :
    (F.filter Seventh.incoming).length = 15 ∧ effective F = 1 ∧ over F = 1 ∧
    (F.filter aux2).length = 0 ∧ primary (col 2) ⊆ (exits2 F).map val ∧
    ∃ (x : Mask) (r : Nib) (U : List Nib), link (base F) x ∧ r ∈ U ∧ Reach [] U ∧ tightRole x r U := by
  apply exactJoint ok
  obtain ⟨a,b⟩ := overVisible ok
  rcases h with t|⟨n,t⟩
  · omega
  have := b n
  omega

def indicator (F : List Gate) := if Joint.paid F 4 = 0 then 0 else 1
def subtotal (F : List Gate) := (F.filter allExt).length + (F.filter aux2).length

/-- The alternatives refer only to actual roots. The fourth bit plane
contributes one unit when its paid stage is nonempty. -/
structure RealBoundary (F : List Gate) : Prop where
  witness : disagreement F
  real : 1 ≤ effective F
  count : effective F + subtotal F + indicator F ≤ 14
  minimum : 12 ≤ (F.filter allExt).length
  slots : full F + resets F ≤ 2
  two : effective F = 2 → (F.filter aux2).length = 0 ∧ (F.filter allExt).length = 12 ∧
      full F = 0 ∧ resets F = 2 ∧ over F = 2 ∧ (F.filter Seventh.incoming).length = 15
  one : effective F = 1 → singleCondition (base F) (subtotal F - 12) ∨
      (extraExit F ∧ (F.filter aux2).length = 1 ∧ (F.filter allExt).length = 12 ∧
        over F = 1 ∧ (F.filter Seventh.incoming).length = 15)
  parity : effective F + subtotal F + indicator F = 14 →
    7 ≤ (F.filter Seventh.highOnly).length ∧
    (∀ x ∈ wires F, Triple.act x → TwoGap.Shear.odd x = false) ∧
    over F + (F.filter Seventh.incoming).length + (F.filter aux2).length + indicator F ≤ 17

theorem real76 (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    RealBoundary F := by
  have t := allBudget p cl
  change 62 + effective F + _ + _ + indicator F ≤ F.length at t
  obtain ⟨lo,_,d⟩ := cap76 p cl l
  change resets F + _ + _ ≤ 2 at lo
  have ex := (exitPressure76 p l cl).1
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (exits2 F).length by omega)
  have ft := fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  have ext := allExtCount F
  have e : 12 ≤ (F.filter allExt).length := by omega
  have bad : ¬stable F := by
    intro z
    have := (jointBoth p z (by omega)).1
    omega
  have pos : 1 ≤ effective F := Nat.le_of_not_gt (fun h => bad (stableZero (by omega)))
  obtain ⟨a,b,_⟩ := compareRepeats F
  have par (eq : effective F + subtotal F + indicator F = 14) :
      7 ≤ (F.filter Seventh.highOnly).length ∧
      (∀ x ∈ wires F, Triple.act x → TwoGap.Shear.odd x = false) ∧
      over F + (F.filter Seventh.incoming).length + (F.filter aux2).length + indicator F ≤ 17 := by
    have h : F.length ≤ 62 + effective F + (F.filter allExt).length +
        (F.filter aux2).length + indicator F := by unfold subtotal at eq;omega
    obtain ⟨s,u,v⟩ := allParity p cl h
    rw [split_charge] at s
    have := Seventh.counts F
    have := visibleAux p cl
    unfold indicator
    exact ⟨u,v,by omega⟩
  refine ⟨Classical.byContradiction (fun h => bad (stableOf h)),pos,
    by unfold subtotal;omega,e,by omega,?_,?_,par⟩
  · intro n
    have := (par (by unfold subtotal;omega)).2.2
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  intro n
  by_cases sp : quietAux F
  · left
    obtain ⟨x,r,U,v,j,k,h,u⟩ := allRole p sp (quietExitsAux p sp (by omega)) n (by omega)
    exact ⟨x,r,U,v,j,k,h,fun y => u (by unfold subtotal at y;omega)⟩
  have az : 1 ≤ (F.filter aux2).length := by
    apply Nat.le_of_not_gt;intro h
    exact sp fun _ q => by have := List.length_pos_of_mem q;omega
  have := (par (by unfold subtotal;omega)).2.2
  exact .inr ⟨specialExit p cl sp,by omega,by omega,by omega,by omega⟩

theorem stable77 (p : Valid F) (cl : Clean F [5,6,7]) (n : stable F) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  have h := (real76 p (by omega) cl).real
  have e := (jointBoth p n (by have := (exitPressure76 p (by omega) cl).1;omega)).1
  have b := allBudget p cl
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
