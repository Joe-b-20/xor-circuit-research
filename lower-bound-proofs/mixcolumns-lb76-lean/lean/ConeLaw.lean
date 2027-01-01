import Cone
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
theorem inputsNonzero (a : wellFormed F) (b : Fresh F) (m : g ∈ F) :
    g.1 ≠ 0 ∧ g.2 ≠ 0 := by
  induction F with
  | nil => contradiction
  | cons h F ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp a
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨fun e => b.1 (by simpa [val,e] using r),fun e => b.1 (by simpa [val,e] using l)⟩
    exact ih w b.2 n

theorem offered {I : Word} (w : containsAll I L) (m : g ∈ L) :
    g.1 ∈ L.map val ++ I ∧ g.2 ∈ L.map val ++ I := by
  induction L with
  | nil => contradiction
  | cons h L ih =>
    obtain ⟨l,r,t⟩ := w
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r⟩
    exact ⟨List.mem_cons_of_mem _ (ih t n).1,List.mem_cons_of_mem _ (ih t n).2⟩

theorem stageMono (p : Valid F) (q : Valid G)
    (t : ∀ h ∈ F, val h ∈ stage F → h ∈ G) : stage F ⊆ stage G := by
  intro x a
  apply ancestors (P:= fun y => y ∈ stage F → y ∈ stage G) p.ok.1 _ _ ((stageInfo p.fr).2.1 a) a
  · exact fun _ m _ _ => (stageInfo q.fr).1 m
  intro h m l r v
  obtain ⟨i,j⟩ := (stageInfo p.fr).2.2.2.1 h m v
  exact keepAll (t h m v) (l i) (r j) (Physical.pureSingle ((stageInfo p.fr).2.2.1 _ v)) q.ok.1 q.fr

theorem backwards (p : Valid G) (sub : L ⊆ G) (inc : stage F ⊆ stage G)
    (w : containsAll (0::stage F) L) (l : Leads G x y)
    (z : y ≠ 0) (a : y ∈ L.map val ++ (0 :: stage G)) :
    x ∈ L.map val ∨ x ∈ stage G := by
  induction l with
  | here => exact (List.mem_append.mp a).imp_right fun v => (List.mem_cons.mp v).resolve_left z
  | @via y h _ m e ih =>
    have b := inputsNonzero p.ok.1 p.fr m
    apply ih (by rcases e with rfl|rfl;exact b.1;exact b.2)
    rcases List.mem_append.mp a with n|n
    · obtain ⟨j,k,t⟩ := List.mem_map.mp n
      have f := sameGate p.fr m (sub k) t
      subst j
      have v := offered w k
      have d : y ∈ L.map val ++ (0::stage F) := by rcases e with rfl|rfl;exact v.1;exact v.2
      exact List.mem_append.mpr ((List.mem_append.mp d).imp_right fun h =>
        List.mem_cons.mpr ((List.mem_cons.mp h).imp_right fun y => inc y))
    have v := (stageInfo p.fr).2.2.2.1 _ m ((List.mem_cons.mp n).resolve_left z)
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (by rcases e with rfl|rfl;exact v.1;exact v.2)))

theorem limitCone (p : Valid G) (sub : L ⊆ G) (inc : stage F ⊆ stage G)
    (w : Offer F r L) : cone G r ⊆ L := by
  intro g m
  obtain ⟨u,j⟩ := List.mem_filter.mp m
  obtain ⟨n,i,h,v,y,k,l⟩ := of_decide_eq_true j
  have t : y ≠ 0 := fun e => (show (0 : Mask) ∉ outputs by native_decide)
    (e ▸ (Zones.zoneSeeds _ h).2.2 k)
  have a := w.2 _ h (beq_iff_eq.mp v) k
  have b := backwards p sub inc w.1 l t
    (List.mem_append.mpr ((List.mem_append.mp a).imp_right fun y =>
      List.mem_cons.mpr ((List.mem_cons.mp y).imp_right fun z => inc z)))
  obtain ⟨h,d,e⟩ := List.mem_map.mp (b.resolve_right n)
  exact sameGate p.fr u (sub d) e ▸ d

theorem keptCone (z : ¬ B r) : cone F r ⊆ outside F B := by
  intro g m
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  obtain ⟨_,i,u,v,y⟩ := of_decide_eq_true b
  have e : block i = r := beq_iff_eq.mp v
  exact List.mem_filter.mpr ⟨a,decide_eq_true (.inr ⟨i,u,by simp [e,z],y⟩)⟩

theorem cheapCone (p : Valid G) (sub : L ⊆ G) (inc : stage F ⊆ stage G)
    (w : Offer F r L) : (cone G r).length ≤ L.length :=
  subLen ((gatesND p.fr).filter _) (limitCone p sub inc w)

end
end MC.Cut.Strip.Fold.Triad.Core
