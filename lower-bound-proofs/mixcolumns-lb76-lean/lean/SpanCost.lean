import SpanAmount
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

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
theorem midCost (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (a : T ∈ stage F) (t : localTo 7 T) (nz : T ≠ 0)
    (d : ∀ i ∈ positions, block i = 3 → Mono ρ i T)
    {l : Nat} (pay : ∀ P, Build F P →
      ∃ Q, Build F Q ∧ Extends P Q ∧ Ready Q ρ ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + l) :
    88 + savings F ρ ≤ F.length + damages ρ 1 + damages ρ 7 + 6 + l := by
  have s : 7 ∈ positions := by decide
  have v : nib 7 T ≠ 0 := by
    intro w;have z := spreadEq s t;rw [w] at z
    exact nz (z.symm.trans (by decide))
  obtain ⟨f,h,c⟩ := limit (book F 7) (fixes 7 s F p) (feasible p) (nib 7 T) (has p a) v
  obtain ⟨P,b,im,k⟩ := supply p s a t f
  have y : Installed F P (midMap (project 7 T f)) := by
    intro i _ x m;unfold midMap;split
    · exact im x m
    exact List.mem_cons_of_mem _ (b.cover m)
  obtain ⟨Q,r,w,u⟩ := (middle p q e t f).allocate p e b y
  obtain ⟨A,o,j,g,x⟩ := pay _ r
  have z := finalPrice p q e a h d o g (fun _ m _ s t => (w _ m _ s t).more j)
  omega

theorem onStage (p : Valid F) (q : Only F 7) (m : a ∈ arrivals F r) :
    signal F a ∈ stage F := by
  apply Classical.byContradiction;intro n
  obtain ⟨eq,l,h,_⟩ := importedValue p m n
  have w := q.signals _ _ m
  rw [eq] at w
  exact nonstage (arrival.mp m).2.1 (keepAll (arrival.mp m).1 l h
    (laneOf (by decide : 7 ∈ positions) w) p.ok.1 p.fr)

theorem bySignal (p : Valid F) (q : Only F 7) (m : g ∈ F) (n : val g ∉ stage F)
    (arm : x = g.1 ∨ x = g.2) (o : omitArm F g x) :
    ∃ i, (i,g) ∈ arrivals F (block i) ∧ signal F (i,g) = x := by
  obtain ⟨i,d,y,h⟩ := originArm p m n arm o
  have c := singleRaw p d (onStage p q d)
  change (rawIn F i g.1 = 0 ∧ rawIn F i g.2 = g.2) ∨
    (rawIn F i g.2 = 0 ∧ rawIn F i g.1 = g.1) at c
  refine ⟨i,d,?_⟩
  change rawIn F i g.1 ^^^ rawIn F i g.2 = x
  rcases arm with rfl|rfl <;> bv_decide

theorem monoOf (p : Valid F) (q : Only F 7) (e : Edit F ρ) (s : j ∈ positions)
    (k : ∀ i g, Impact F 7 j i g → signal F (i,g) = T) : Mono ρ j T := by
  intro x m
  apply e.outputSpan p s (D:=EitherZero T) ⟨.inl rfl,fun h k => xorClosed h k⟩ _ m
  intro g m n u
  have side (x) (a : x = g.1 ∨ x = g.2) : EitherZero T (seeAt j (lost F g x)) := by
    unfold Harbor.lost
    split
    next h =>
      obtain ⟨i,d,l⟩ := bySignal p q m n a h
      rw [←l,viewLaw s (by decide : 7 ∈ positions) (q.signals _ _ d)]
      split
      next v => exact .inr (k _ _ ⟨d,u,v⟩)
      exact .inl rfl
    exact .inl (by simp [seeAt])
  have z := xorClosed (side _ (.inl rfl)) (side _ (.inr rfl))
  unfold Harbor.leak
  unfold EitherZero seeAt at z ⊢;bv_decide

theorem cheapMiddle (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (a : T ∈ stage F) (t : localTo 7 T) (nz : T ≠ 0)
    (d : ∀ j ∈ positions, block j = 3 → ∀ i g, Impact F 7 j i g → signal F (i,g) = T)
    (o : Outside F ρ) : 88 + savings F ρ ≤ F.length + damages ρ 1 + damages ρ 7 + 6 := by
  exact midCost p q e a t nz (fun _ s u => monoOf p q e s (d _ s u)) (l:=0)
    (fun P k => ⟨P,k,stays _,outsideReady k o,by omega⟩)
end SpanX

end
end MC.Cut.Strip.Fold
