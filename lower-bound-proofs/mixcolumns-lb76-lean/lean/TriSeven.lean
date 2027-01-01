import TriShape
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

theorem district (p : Valid F) (lane : Ripple.InStripe F r 7) (m : a ∈ arrivals F r) :
    District F r 7 := by
  refine ⟨p,by decide,lane,?_⟩
  intro i s e h
  obtain ⟨_,u,v,k⟩ := arrival.mp m
  have z := (List.mem_filter.mp u).1
  have j := (show ∀ i ∈ positions, ∀ j ∈ positions, block i = block j → Portals.view i 7 →
      Portals.view j 7 by native_decide) _ s _ z (e.trans v.symm) h
  have l := viewLaw z (by decide) (lane _ m)
  rw [if_pos j] at l
  apply k
  unfold Portals.signal seeAt Flow.incoming rawIn Flow.rest at l
  unfold Flow.incoming rawIn Flow.rest
  unfold seeAt at *
  split at l <;> split at l <;> simp_all only [↓reduceIte] <;> bv_decide

structure Solo (F : List Gate) (r : Nat) (ρ : Mask → Mask) : Prop where
  q : District F r 7
  nf : ¬Forked F r
  lin : Lin ρ
  fix : ∀ x, localTo 7 x → ρ x = x
  away : ∀ j, j ≠ r → ∀ a ∈ arrivals F j, ρ (Portals.signal F a) = 0

theorem only7 (q : District F r 7) (s : i ∈ positions) (e : block i = r) :
    i = r ∧ (r = 2 ∨ r = 5 ∨ r = 6) := by
  rw [←e]
  exact (show ∀ i ∈ positions, ¬Portals.view i 7 →
    i = block i ∧ (block i = 2 ∨ block i = 5 ∨ block i = 6) by native_decide) _ s (q.outside _ s e)

theorem Solo.part (b : Solo F r ρ) (x : Mask) :
    ρ x ^^^ ρ (erase 7 x) = x &&& stripe 7 := by
  rw [←b.lin.linear,show x ^^^ erase 7 x = x &&& stripe 7 by unfold erase;bv_decide]
  exact b.fix _ (by unfold localTo;bv_decide)

theorem Solo.move (b : Solo F r ρ) (s : i ∈ positions)
    (e : block i = r) (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) :
    seeAt i (ρ x) = ρ (erase 7 x) ∧ (seeAt i (ρ x) = ρ x ↔ erase 7 x = x) := by
  rw [b.lin.comm _ s,b.q.mask s e m n u]
  refine ⟨rfl,fun h => ?_,fun h => congrArg ρ h⟩
  have z := b.part x;unfold erase at *;bv_decide

theorem Solo.same (b : Solo F r ρ) : Aligned F ρ := by
  intro x m n i s j t u v e
  by_cases l : block i = r
  · exact (b.move s l m n u).1.trans (b.move t (e.symm.trans l) m n v).1.symm
  exact (b.lin.fit b.q.ok (b.away _ l) s rfl m n u).trans
    (b.lin.fit b.q.ok (b.away _ l) t e.symm m n v).symm

theorem Solo.border (b : Solo F r ρ) (l : (targets F r 7).map ρ ⊆ top P) : Border F ρ P := by
  intro g mg ng i u x e n a h
  by_cases k : block i = r
  · exact endEdge b.q b.nf (fun _ s t _ => b.move s t)
      (fun _ m => l (List.mem_map_of_mem m)) mg ng u k e n a h
  obtain ⟨o,v⟩ := b.q.ok.closed _ mg _ u.1 u.2.1
  obtain ⟨j,y⟩ := parents b.q.ok mg
  exact (h (b.lin.fit b.q.ok (b.away _ k) u.1 rfl (by rcases e with rfl|rfl <;> assumption)
    n (by rcases e with rfl|rfl <;> assumption))).elim

theorem Solo.region (b : Solo F r ρ) (m : x ∈ (targets F r 7).map ρ) :
    (r = 2 → localTo 1 x ∨ localTo 2 x) ∧ (r = 5 → localTo 4 x) ∧ (r = 6 → localTo 6 x) := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,v,n,i,s,e,u,a,d,j,t,k,w⟩ := originTarget b.q mz
  have l := b.lin.fit b.q.ok (b.away _ k) t rfl v n w
  have h := (only7 b.q s e).1
  rw [←h]
  have g : Portals.view j 7 := by
    apply Classical.byContradiction;intro neg
    have inv := (show ∀ j ∈ positions, ¬Portals.view j 7 → Lens.window j &&& stripe 7 = 0
      by native_decide) _ t neg
    have sl : ρ (y &&& stripe 7) = y &&& stripe 7 := b.fix _ (by unfold localTo;bv_decide)
    have y1 := b.q.mask s e v n u
    have slice (x : Mask) : seeAt 0 (seeAt 7 x) = x &&& stripe 7 := by
      have masks : Lens.window 7 &&& Lens.window 0 = stripe 7 := by native_decide
      unfold seeAt;bv_decide
    have c := b.lin.comm 0 (by decide) (seeAt 7 y)
    rw [←b.lin.comm 7 (by decide),slice,slice,sl] at c
    have z1 : y &&& stripe 7 = 0 := by unfold seeAt at l;bv_decide
    apply d;rw [a,y1];unfold erase;bv_decide
  have law := (show ∀ i ∈ positions, ∀ j ∈ positions, Portals.view j 7 →
    (i = 2 → localTo 1 (Lens.window i &&& Lens.window j) ∨ localTo 2 (Lens.window i &&& Lens.window j)) ∧
    (i = 5 → localTo 4 (Lens.window i &&& Lens.window j)) ∧
    (i = 6 → localTo 6 (Lens.window i &&& Lens.window j)) by unfold localTo;native_decide) _ s _ t g
  rw [a,← b.lin.comm _ s]
  unfold localTo at law ⊢;unfold seeAt at l ⊢
  refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_⟩
  · have := law.1 eq;bv_decide
  · have := law.2.1 eq;bv_decide
  have := law.2.2 eq;bv_decide

end Triad
end
end MC.Cut.Strip.Fold
