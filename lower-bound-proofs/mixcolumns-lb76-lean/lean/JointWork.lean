import JointBounds
import JointLive
import JointEnd
import JointSpanSeven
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
variable {G : List Gate} {B : List (Nib × Mask)}

theorem locateLarge (sub : F.Sublist G) (m : x ∈ wires F) (q : ¬quiet x) :
    x ∈ (F.filter incoming).map val ++ base G := by
  have b : (base F).Sublist (base G) :=
    List.Sublist.append ((sub.filter charged).map val) (List.Sublist.refl _)
  exact List.mem_append.mpr ((List.mem_append.mp (locate m q)).imp_right (fun i => b.subset i))

theorem growKnown (h : known B U) (s : U ⊆ V) : known B V :=
  fun a m => (h a m).imp_right (fun i => s i)

structure Work (G F : List Gate) (T B : List (Nib × Mask)) (U : List Nib) : Prop where
  pend : pending F T
  ready : readyQ F T
  supp : supported B ((F.filter incoming).map val ++ base G)
  bal : balanced B
  total : mass B = 0
  span : spanQ G F T
  spanSeven : span7 G F T
  align : aligned T B
  q : known T U
  v : known B U

theorem takeEntry (sub : F.Sublist G) (wf : wellFormed (g::F)) (mg : g ∈ G) (j : incoming g)
    (a : Work G (g::F) T B U) :
    ∃ V, Work G F (joinQ g T B) (moved (val g) (tail g) B) V ∧
      V.length + (joinQ g T B).length +
      ((moved (val g) (tail g) B).length + 2*(exits2 F).length - 3) ≤
      U.length + T.length + (B.length + 2*(exits2 F).length - 3) + (if allExt g then 1 else 0) := by
  obtain ⟨V,k,l,u⟩ := enterBudget g a.q a.total a.v (exits2 F).length
  have w := a.supp
  rw [List.filter_cons,if_pos j,List.map_cons,List.cons_append] at w
  obtain ⟨e,_,n⟩ := edgeData j
  obtain ⟨⟨f,r⟩,_⟩ := wf_cons.mp wf
  have z : tail g ∈ wires F := by unfold tail;split <;> assumption
  refine ⟨V,⟨pendingEnter a.pend B,readyEnter a.ready wf j B,
    shrink (val g) (tail g) w (.inr (locateLarge sub z n)),moveBal a.bal e,?_,
    spanEnter j a.span B,spanEnter7 mg j a.spanSeven B,enterAlign j a.align,k,l⟩,u⟩
  unfold mass
  rw [moveRead (x:=val g) (y:=tail g) (b:=fun _ => true) rfl]
  exact a.total

theorem takeLift (sub : F.Sublist G) (wf : wellFormed (g::F)) (fr : Fresh (g::F))
    (j : ¬incoming g) (m : val g ∈ T.map Prod.snd) (x : ¬quiet g.1) (y : ¬quiet g.2)
    (d : key g.1 = key g.2) (a : Work G (g::F) T B U) :
    ∃ V, Work G F (rest (val g) T) (liftW g T B) V ∧
      V.length + (rest (val g) T).length + 1 ≤ U.length + T.length := by
  obtain ⟨V,_,k,l,u⟩ := payLift g m a.q a.v
  have w := a.supp
  rw [List.filter_cons,if_neg j] at w
  obtain ⟨⟨f,r⟩,_⟩ := wf_cons.mp wf
  refine ⟨V,⟨pendingRest a.pend fr,readyRest a.ready,?_,liftBal g d a.bal T,liftMass g a.total T,
    spanLift wf x y (spanSkip j a.span),spanLift7 wf x y (spanSkip7 j a.spanSeven),liftAlign g a.align,k,l⟩,u⟩
  intro b h
  rcases List.mem_cons.mp h with rfl|h
  · exact locateLarge sub f x
  rcases List.mem_cons.mp h with rfl|h
  · exact locateLarge sub r y
  exact w _ h

theorem takePull (wf : wellFormed (g::F)) (fr : Fresh (g::F))
    (j : ¬incoming g) (m : val g ∈ T.map Prod.snd) (x : quiet g.1) (y : quiet g.2)
    (a : Work G (g::F) T B U) :
    ∃ V, Work G F (pull g T) B V ∧ V.length + (pull g T).length ≤ U.length + T.length + 1 := by
  obtain ⟨V,s,k,u⟩ := payPull g m a.q
  have w := a.supp
  rw [List.filter_cons,if_neg j] at w
  exact ⟨V,⟨pendingPull a.pend fr,readyPull a.ready wf x y,w,a.bal,a.total,
    spanPull g (spanSkip j a.span),spanPull7 g (spanSkip7 j a.spanSeven),pullAlign g a.align,k,growKnown a.v s⟩,u⟩

theorem takeSkip (j : ¬incoming g)
    (v : val g ∉ T.map Prod.snd ∨ ¬quiet (val g) ∨ val g &&& in12 = 0)
    (a : Work G (g::F) T B U) : Work G F T B U := by
  have w := a.supp
  rw [List.filter_cons,if_neg j] at w
  exact ⟨pendingSkip a.pend,readySkip a.ready v,w,a.bal,a.total,spanSkip j a.span,spanSkip7 j a.spanSeven,a.align,a.q,a.v⟩
end
end MC.Cut.Strip.Fold.Triad.Exterior
