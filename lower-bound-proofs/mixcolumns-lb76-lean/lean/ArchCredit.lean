import ArchMenu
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

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
theorem priced (p : Valid F) (s : t ∈ positions) (l : localTo t T)
    (m : T ∈ stage F) (nz : T ≠ 0) :
    ∃ f : Nib, dot f (nib t T) ∧
    ∃ K : Word, K.Nodup ∧ K ⊆ stage F ∧ K ⊆ F.map val ∧
    (∀ x ∈ K, localTo t x ∧ x ≠ 0) ∧
    ∀ P, Build [] P → ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ T ∈ top Q ∧
       (∀ x ∈ K ++ inputs, project t T f x ∈ top Q) ∧ Bundle.totalCost Q + globalCost (t == 7) f ≤ Bundle.totalCost P + K.length + price t (nib t T) := by
  by_cases both : t = 7 ∧ dot 15 (nib t T)
  case neg =>
    obtain ⟨f,h,a,K,n,g,w,d,k⟩ := flexible p s l m nz
    refine ⟨f,h,K,n,g,w,d,?_⟩
    intro P hp
    obtain ⟨Q,b,v,x,y,c⟩ := k P hp
    refine ⟨Q,b,v,x,y,?_⟩
    by_cases e : t = 7
    · rw [price,if_pos e,if_neg (fun y => both ⟨e,y⟩),show (t == 7) = true by simp [e],fiveLast _ a];omega
    rw [price,if_neg e,show (t == 7) = false by simp [e],a];omega
  have n : nib t T ≠ 0 := by
    intro z
    have y := MC.Cut.extract t s T 0 (z.trans (nib0 t).symm)
    exact nz (by simpa [show T &&& stripe t = T from l] using y)
  have h : member (book F t) (nib t T) := by
    rw [index,spreadEq s l];exact List.mem_cons_of_mem _ m
  have a : (menus (nib t T)).any (fun L => L.all (member (book F t))) := by
    rcases menuTable _ (fixes t s F p) _ h n with q|q|q
    · exact q
    · have z : ∀ D : BitVec 16, ∀ u : Nib, ¬member (dropNib D u) u := by native_decide
      exact (z _ _ (menuClosed p s m _ q)).elim
    have z : ∀ u : Nib, member 0x117 u → menus u = [[]] := by decide
    rw [z _ (menuClosed p s m _ q)];rfl
  obtain ⟨L,u,e⟩ := List.any_eq_true.mp a
  obtain ⟨nd,b,d,w,v,i,c⟩ := oddRecipes t s _ both.2 L u
  let K := L.map (Replay.spread t)
  have exc (x) (q : x ∈ K) : x ∉ (0:Mask)::inputs := by
    have := List.all_eq_true.mp b x q
    simpa using this
  have st : K ⊆ stage F := by
    intro x y
    obtain ⟨r,j,rfl⟩ := List.mem_map.mp y
    exact (List.mem_cons.mp ((index _ _ _).mp (List.all_eq_true.mp e _ j))).resolve_left
      (fun a => exc _ y (List.mem_cons.mpr (.inl a)))
  have vs : K ⊆ F.map val := by
    intro x y
    exact (List.mem_append.mp ((stageInfo p.fr).2.1 (st y))).resolve_right
      (fun z => exc x y (List.mem_cons_of_mem _ z))
  rw [spreadEq s l] at v i
  refine ⟨15,d,K,nd,st,vs,?_,?_⟩
  · intro x y
    obtain ⟨r,j,rfl⟩ := List.mem_map.mp y
    exact ⟨(show ∀ i ∈ positions, ∀ r : Nib, localTo i (Replay.spread i r) by
      unfold localTo;native_decide) t s r,fun z => exc _ y (List.mem_cons.mpr (.inl z))⟩
  intro P hp
  have sub : (0:Mask)::inputs ⊆ top P := fun _ h => List.mem_cons.mpr
    ((List.mem_cons.mp h).imp_right fun k => (stageInfo hp.fr).1 k)
  obtain ⟨Q,d0,grow,all,cap⟩ := runList hp sub w
  refine ⟨Q,d0,grow,all (List.contains_iff_mem.mp v),?_,by
    rw [price,if_pos both.1,if_pos both.2,show (t == 7) = true by simp [both.1],
      show globalCost true 15 = 4 by decide]
    unfold K;omega⟩
  exact fun _ y => all (List.contains_iff_mem.mp (List.all_eq_true.mp i _ y))

end Bridge

end
end MC.Cut.Strip.Fold
