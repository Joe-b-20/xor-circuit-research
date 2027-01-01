import Simultaneous
import CarrierRank
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word}

theorem dualRun (p : Valid F) (w : Window B M)
    (s : L ⊆ F) (wf : wellFormed L) :
    ∃ J, containsAll (bank F) J ∧
      (∀ z ∈ wires L, (reaches F B z → z &&& M ∈ avail F J) ∧
                       (reaches F (complement B) z → z ∈ avail F J)) ∧
      J.length + (L.filter (saved F B M)).length ≤
      (L.filter (raw F)).length + (L.filter (paidMix F B M)).length := by
  induction L with
  | nil =>
    refine ⟨[],True.intro,?_,by simp⟩
    intro z m
    have a : z ∈ 0 :: stage F := List.mem_cons_of_mem _ ((stageInfo p.fr).1 m)
    refine ⟨fun _ => ?_,fun _ => bankFull p a⟩
    rcases stageProject p w a with e|e <;> rw [e]
    · exact bankFull p List.mem_cons_self
    exact bankFull p a
  | cons g L ih =>
    obtain ⟨t,u⟩ := List.cons_subset.mp s
    obtain ⟨⟨l,r⟩,d⟩ := wf_cons.mp wf
    obtain ⟨H,b,h,y⟩ := ih u d
    obtain ⟨J,c,f,a,o,k⟩ := nextImages (g:=g) p w b
      (fun z => ⟨(h _ l).1 (follow t z).1,(h _ r).1 (follow t z).2⟩)
      (fun z => ⟨(h _ l).2 (follow t z).1,(h _ r).2 (follow t z).2⟩)
    refine ⟨J,c,?_,?_⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨a,o⟩
      exact ⟨fun v => f ((h _ m).1 v),fun v => f ((h _ m).2 v)⟩
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    cases i : saved F B M g <;> cases j : raw F g <;> cases t : paidMix F B M g <;>
      simp [i,j,t] at k ⊢ <;> omega

/-- Local shared results need only one implementation, even if their
    old operands contained outside bits. This construction counts a
    second gate only at a mixed result with a live projected computation. -/
theorem physicalPrice (p : Valid F) (w : Window B M) :
    ∃ G, Computes G ∧ Fresh G ∧ G.length + (erased F B M).length ≤
      F.length + (F.filter (paidMix F B M)).length := by
  obtain ⟨J,a,v,b⟩ := dualRun p w (List.Subset.refl F) p.ok.1
  have run := ready (outsideOK p whole).1 a
  have goals : outputs ⊆ (J ++ outside F whole).map val ++ (0::inputs) := by
    rw [List.map_append,List.append_assoc]
    intro x m
    obtain ⟨i,q,d⟩ := List.mem_flatMap.mp (outputCover m)
    obtain ⟨l,r⟩ := v _ (p.ok.2 _ m)
    by_cases e : B (block i)
    · have k := l ⟨i,q,e,x,d,.here⟩
      rw [w.outputs x ⟨i,q,e,d⟩] at k;exact k
    exact r ⟨i,q,by simp [complement,e],x,d,.here⟩
  obtain ⟨G,c,t,h,_⟩ := assemble run goals
  have rawEq : F.filter (raw F) = remnant F whole := by
    apply List.filter_congr
    intro g m
    simp [raw,wanted,whole,reaches]
  have e : F.filter (saved F B M) = erased F B M := by
    rw [erased,remnant,List.filter_filter]
    apply List.filter_congr
    intro g _
    exact Bool.and_comm _ _
  rw [rawEq,e] at b
  rw [List.length_append] at h
  have z := splitLength F whole
  exact ⟨G,c,t,by omega⟩

theorem liveCost (F : List Gate) (B : Nat → Bool) (M : Mask) :
    (F.filter (paidMix F B M)).length ≤
      ((carriers F B M).filter (fun g => decide (g.1 &&& M ≠ 0 ∧ g.2 &&& M ≠ 0))).length := by
  let test := fun g : Gate => decide (g.1 &&& M ≠ 0 ∧ g.2 &&& M ≠ 0)
  have e : (F.filter (paidMix F B M)) =
      ((carriers F B M).filter test).filter (live F M) := by
    rw [carriers,List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro g _
    by_cases d : live F M g
    · obtain ⟨a,b,_⟩ := of_decide_eq_true d
      have t : test g := decide_eq_true ⟨a,b⟩
      simp [paidMix,d,t]
    simp [paidMix,d]
  rw [e];exact List.length_filter_le _ _

theorem rankPrice (p : Valid F) (w : Window B M) (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    ∃ G, Computes G ∧ Fresh G ∧ G.length + (erased F B M).length + I.length ≤
      F.length + (carriers F B M).length := by
  obtain ⟨G,c,t,h⟩ := physicalPrice p w
  have j := rankAndPairs p w nd s
  have k := liveCost F B M
  exact ⟨G,c,t,by omega⟩

theorem rankFloor (p : Minimum F) (w : Window B M) (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    (erased F B M).length + I.length ≤ (carriers F B M).length := by
  obtain ⟨G,c,_,h⟩ := rankPrice (MinimumValid p) w nd s
  have := p.2 G c;omega

#print axioms physicalPrice
#print axioms rankPrice
#print axioms rankFloor
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
