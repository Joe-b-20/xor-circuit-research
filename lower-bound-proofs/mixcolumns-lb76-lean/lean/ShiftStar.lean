import MixedStar
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M T : Mask} {a b c : Gate} {f : Mask → Mask}
namespace Star
variable (S : Star F B M a)
include S
theorem shiftedRoot (p : Valid F) (w : Window B M) :
    val a &&& M ∈ free F B ∧ reaches F B (val a &&& M) := by
  obtain ⟨m,c,_⟩ := mx S.root
  have y := (S.rootGate p w).left
  have r := follow m (acrossIff.mp c).2.1
  refine ⟨?_, y.elim (fun h => h.symm ▸ r.1) (fun h => h.symm ▸ r.2)⟩
  by_cases t : val a &&& M ∈ stage F
  · exact (outsideOK p B).2.1 (List.mem_cons_of_mem _ t)
  obtain ⟨g,k,e,q,_⟩ := acrossParent p m c y t
  rw [←e];exact freePeer k q

theorem shiftedChild (p : Valid F) (m : g ∈ carriers F B M)
    (d : reaches F (singleBlock r) (val g)) :
    val g ^^^ val a ∈ pool F B M r := by
  by_cases e : g = a
  · subst g;exact List.mem_append.mpr (.inr (by simp))
  have y : EitherGate g (val a) (val g ^^^ val a) := childPair (S.rays _ m e)
  obtain ⟨j,c,_⟩ := mx m
  have f : reaches F (singleBlock r) (val g ^^^ val a) :=
    y.swap.left.elim (fun h => h.symm ▸ (follow j d).1) (fun h => h.symm ▸ (follow j d).2)
  have eq := S.equal _ m
  apply available p _ f
  · unfold ext at eq;bv_decide
  by_cases t : val g ^^^ val a ∈ stage F
  · exact (outsideOK p B).2.1 (List.mem_cons_of_mem _ t)
  obtain ⟨b,k,v,q,_⟩ := acrossParent p j c y.swap.left t
  rw [←v];exact freePeer k q

/-- A star is forced to borrow a nonstage local mask from another block.
    Some selected block needs the common exterior but never sees the root. -/
theorem missesRoot (p : Timely F) (w : Window B M) :
    port F B (ext M a) ∧ val a &&& M ∉ stage F ∧
    ∃ r ∈ blocks, B r ∧ reaches F (singleBlock r) (ext M a) ∧
       ¬reaches F (singleBlock r) (val a &&& M) := by
  obtain ⟨m,c,k,n⟩ := mx S.root
  obtain ⟨i,v,o⟩ := bitOff (M:=M) n (by unfold ext;bv_decide)
  obtain ⟨bank,d⟩ := S.shiftedRoot p.valid w
  apply Classical.byContradiction;intro no
  apply noLocalShift p.toLeast w (S.closed p w) (List.length_pos_of_mem S.root)
    (shearAt i (val a)) (shearAdd _ _) (fun _ t => shearFixed o t _)
  intro r b u x h reach bad
  have eq := (uniformPorts p.toLeast w n (exteriorFree p.toLeast w S.root S.equal) S.equal h).resolve_left
    (fun j => bad (by bv_decide))
  have bit : x.getLsbD i := by
    have hx : (x &&& ~~~M).getLsbD i := eq.symm ▸ v
    simp [o] at hx;exact hx.1
  rw [shearAt,if_pos bit]
  by_cases z : x &&& M = 0
  · have tx : x = ext M a := by bv_decide
    subst x
    rw [show ext M a ^^^ val a = val a &&& M by unfold ext;bv_decide]
    by_cases j : val a &&& M ∈ stage F
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ j))
    have r1 : reaches F (singleBlock r) (val a &&& M) :=
      Classical.byContradiction (fun e => no ⟨h,j,r,b,u,reach,e⟩)
    exact available p.valid bank r1 (by bv_decide)
  have y : x ∉ 0::stage F := fun j => bad ((stageProject p.valid w j).resolve_left z)
  obtain ⟨g,t,rfl,q⟩ := sharedSource p.toLeast B x h.1 h.2 y
  exact S.shiftedChild p.valid (mix t q z bad) reach

theorem impossible (p : Timely F) (w : Window B M)
    (one : ∀ j, B j → B r → j = r) (b : B r) : False := by
  obtain ⟨_,_,i,_,u,_,n⟩ := S.missesRoot p w
  obtain ⟨j,h,t,k⟩ := (S.shiftedRoot p.valid w).2
  exact n ⟨j,h,beq_iff_eq.mpr ((one _ t b).trans (one _ u b).symm),k⟩

end Star

theorem noSingleStar (p : Timely F) (w : Window (singleBlock r) M)
    (s : Star F (singleBlock r) M a) : False :=
  s.impossible p w (r:=r) (fun _ h _ => beq_iff_eq.mp h) (by simp [singleBlock])
#print axioms Star.missesRoot
#print axioms noSingleStar
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
