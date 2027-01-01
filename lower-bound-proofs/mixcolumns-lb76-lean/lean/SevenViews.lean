import SevenCore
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
namespace Seven
variable {w s u v : Nat} {X Y Z : Mask} {a d : Spot} {f : Nib} {N : Nat}

def NarrowR (r : Nat) (x : Mask) :=
  (r = 2 → localTo 1 x ∨ localTo 2 x) ∧ (r = 5 → localTo 4 x) ∧ (r = 6 → localTo 6 x)

/-- A transfer needed on the nonbranching side either uses a single
ordinary stripe or carries the entire two-stripe entry of the opposite block. -/
theorem Twin.left (q : Twin F r s u v X Y Z) (m : x ∈ targets F r 7) :
    NarrowR r x ∨ Face r u v ∧ x = Y ^^^ Z := by
  obtain ⟨y,w,n,i,a,e,h,l,m,j,b,k,z⟩ := originTarget q.dist m
  have y1 : seeAt i y ≠ y := fun f => m (l.trans f)
  have p1 := ((q.rest a w n h y1).resolve_right (fun d => q.rs (e.symm.trans d.1))).2
  by_cases c : seeAt j y = y
  · left
    have vis : Portals.view j 7 := by
      have t : seeAt j X = X := by unfold Flow.rest seeAt at *;bv_decide
      rw [viewLaw b q.main.first q.main.x] at t
      exact Classical.byContradiction fun o => q.ind.1.1 (by rw [if_neg o] at t;exact t.symm)
    have law := (show ∀ i ∈ positions, ∀ j ∈ positions, Portals.view j 7 →
      (i = 2 → localTo 1 (Lens.window i &&& Lens.window j) ∨ localTo 2 (Lens.window i &&& Lens.window j)) ∧
      (i = 5 → localTo 4 (Lens.window i &&& Lens.window j)) ∧
      (i = 6 → localTo 6 (Lens.window i &&& Lens.window j)) by unfold localTo;native_decide) _ a _ b vis
    rw [←(only7 q.dist a e).1,l]
    unfold NarrowR localTo;unfold localTo at law;unfold seeAt at c ⊢
    refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_⟩
    · have := law.1 eq;bv_decide
    · have := law.2.1 eq;bv_decide
    have := law.2.2 eq;bv_decide
  have p2 := ((q.rest b w n z c).resolve_left fun d => k d.1).2
  have t := q.dual a b e p1 p2
  exact .inr ⟨t.1,l.trans t.2.1⟩

/-- When a visible mask is missing from the stage, the other user must see
the full wire. If both users hide parts, the visible mask is precisely X. -/
theorem Twin.right (q : Twin F r s u v X Y Z)
    (m : splitUse F s id x) (nz : x ∉ (0:Mask)::stage F) :
    ¬Face r u v ∧ options s u v ∧ localTo (shared s u v) x ∧ physical F s (Y ^^^ Z) x := by
  obtain ⟨i,a,c,y,w,n,h,ac,ne,l⟩ := m
  change seeAt i y ≠ y at ne
  change seeAt i y = x at l
  obtain ⟨j,b,k,z⟩ := (hasOther a c n h ac).2.2
  have p1 := ((q.rest a w n h ne).resolve_left (fun e => q.rs (e.1.symm.trans c))).2
  have r1 := q.blind a p1
  have vis : seeAt j y = y := by
    apply Classical.byContradiction;intro o
    have p2 := (q.rest b w n z o).resolve_right (fun d => k d.1)
    have u1 := (q.dual b a p2.1 p2.2 p1).2.2
    exact nz ((l.symm.trans u1).symm ▸ List.mem_cons_of_mem _ q.main.st)
  have t : seeAt j (Y ^^^ Z) = Y ^^^ Z := by unfold Flow.rest seeAt at *;bv_decide
  have r2 := seePair b q.up q.vp q.ly q.lz q.ind.2.1.1 q.ind.2.2.1.1 q.diff t
  have notFace : ¬Face r u v := by
    intro l1
    have d := (isolated _ q.atR.1 _ b _ q.up _ q.vp q.atR.2.1 q.diff l1.1 l1.2).1 r2.1 r2.2
    have g := (isolated _ q.atR.1 _ a _ q.up _ q.vp q.atR.2.1 q.diff l1.1 l1.2).2 r1.1 r1.2
    have xx : x = 0 := by rw [d] at vis;unfold seeAt at l vis;bv_decide
    exact nz (List.mem_cons.mpr (.inl xx))
  have xn : x ≠ 0 := fun e => nz (List.mem_cons.mpr (.inl e))
  have gap : Lens.window i &&& Lens.window j ≠ 0 := by unfold seeAt at l vis;bv_decide
  have law := (crossing _ a _ b _ q.up _ q.vp q.diff r1.1 r1.2 r2.1 r2.2).2 gap
  rw [c] at law
  refine ⟨notFace,law.1,?_,?_⟩
  · have loc := law.2
    unfold localTo at loc ⊢;unfold seeAt at l vis;bv_decide
  obtain ⟨g,mg,o⟩ := List.mem_map.mp ((List.mem_append.mp w).resolve_right fun h => n ((stageInfo q.ok.fr).1 h))
  exact ⟨nz,g,mg,by unfold Flow.rest at p1;bv_decide,o.symm ▸ n,o.symm ▸ ac,
    i,a,c,o.symm ▸ h,by rw [o,l]⟩

theorem Twin.boundary (q : Twin F r s u v X Y Z) (lin : Lin ρ) (fx : ρ X = X)
    (left : ∀ x ∈ targets F r 7, ρ x ∈ top P)
    (right : ∀ x, splitUse F s id x → ρ x ∈ top P) : Border F ρ P := by
  have move (i) (a : i ∈ positions) (e : block i = r) (x) (m : x ∈ wires F)
      (n : x ∉ stage F) (h : usedAt F i x) :
      seeAt i (ρ x) = ρ (erase 7 x) ∧ (seeAt i (ρ x) = ρ x ↔ erase 7 x = x) := by
    rw [lin.comm _ a]
    have law := q.dist.mask a e m n h
    rw [←law]
    refine ⟨rfl,fun eq => ?_,fun eq => congrArg ρ eq⟩
    apply Classical.byContradiction;intro o
    have z := ((q.rest a m n h o).resolve_right (fun d => q.rs (e.symm.trans d.1))).2
    have y := congrArg ρ z
    unfold Flow.rest at y;rw [lin.linear,eq,fx] at y
    have := q.ind.1.1;bv_decide
  intro g mg ng i a x side n ac ne
  by_cases e : block i = r
  · exact endEdge q.dist q.main.nf move left mg ng a e side n ac ne
  obtain ⟨l,r1⟩ := parents q.ok mg
  obtain ⟨u1,u2⟩ := q.ok.closed _ mg _ a.1 a.2.1
  have m : x ∈ wires F := by rcases side with rfl|rfl <;> assumption
  have h : usedAt F i x := by rcases side with rfl|rfl <;> assumption
  rw [lin.comm _ a.1] at ne ⊢
  have o : seeAt i x ≠ x := fun k => ne (congrArg ρ k)
  have c := ((q.rest a.1 m n h o).resolve_left (fun d => e d.1)).1
  exact right _ ⟨_,a.1,c,_,m,n,h,ac,o,rfl⟩

end Seven
end Triad
end
end MC.Cut.Strip.Fold
