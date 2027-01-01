import MergeState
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
theorem linkLift (x : Mask) (h : link R y) : link (x::R) y := by
  obtain ⟨a,m,b,n,k,v⟩ := h
  exact ⟨a,List.mem_cons_of_mem _ m,b,List.mem_cons_of_mem _ n,k,v⟩

/-- Eliminate the residual requests in key classes. Each repeated key
contributes precisely one slot, including slots with signature zero. -/
theorem finishRoots (w : supported T R) (bal : balanced T) (p : State T U) :
    ∃ (D : List (Nib × Mask)) (V : List Nib), D.length = excess R ∧ (∀ a ∈ D, link R a.2) ∧
      (∀ k, single k → subsum D k = subsum T k) ∧ U ⊆ V ∧ Reach [] V ∧ recorded D V := by
  induction R generalizing T U with
  | nil =>
    cases T with
    | nil => exact ⟨[],U,rfl,fun _ m => (List.not_mem_nil m).elim,fun _ _ => rfl,
        List.Subset.refl _,p.reach,fun _ m => (List.not_mem_nil m).elim⟩
    | cons a t => exact (List.not_mem_nil (w a List.mem_cons_self)).elim
  | cons x xs ih =>
    by_cases h : key x ∈ xs.map key
    · obtain ⟨y,my,eq⟩ := List.mem_map.mp h
      obtain ⟨V,u,l,st⟩ := nextState x y p
      obtain ⟨D,W,d,z,t,a,b,c⟩ := ih (shrink x y w (.inr my)) (moveBal bal eq.symm) st
      refine ⟨(hit x T,x ^^^ y)::D,W,?_,?_,?_,List.Subset.trans u a,b,recordCons (a l) c⟩
      · simp [excess,h,d,Nat.add_comm]
      · intro i m
        rcases List.mem_cons.mp m with rfl|v
        · exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ my,eq.symm,rfl⟩
        exact linkLift _ (z _ v)
      intro k o
      rw [subsum_cons,t k o,moveSub o x y T]
    have hn : hit x T = 0 := by
      have z := bal (key x)
      rw [splitRead _ x T,if_pos (beq_self_eq_true _),observe_none,zerosR] at z
      · exact z
      intro a m e
      obtain ⟨u,v⟩ := List.mem_filter.mp m
      exact h (List.mem_map.mpr ⟨_,(List.mem_cons.mp (w _ u)).resolve_left
        (bne_iff_ne.mp v),beq_iff_eq.mp e⟩)
    obtain ⟨V,u,_,st⟩ := nextState x x p
    obtain ⟨D,W,d,z,t,a,b,c⟩ := ih (shrink x x w (.inl hn)) (moveBal bal rfl) st
    refine ⟨D,W,by simp [excess,h,d],fun i m => linkLift _ (z _ m),?_,
      List.Subset.trans u a,b,c⟩
    intro k o
    rw [t k o,moveSub o x x T]
    simp [chosen]
end MC.Cut.Strip.Fold.Triad.Exterior
