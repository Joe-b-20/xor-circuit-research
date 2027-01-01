import ArchSole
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
theorem needFour (q : Global F 7 T) (l : F.length ≤ 79) : ∃ g, Seen F T 4 2 g := by
  obtain ⟨ρ,e⟩ := editExists q.good
  have v (j) (s : j ∈ positions) (n : j ≠ 1) (m : j ≠ 3) (k : j ≠ 4) (d : j ≠ 7) :
      damages ρ j = 0 := by
    apply Classical.byContradiction;intro h
    obtain ⟨_,_,a⟩ := sourceOf q e s h
    have := places q s a;omega
  have u := damageLine q e
  unfold Ripple.changed at u
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at u
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at u
  have a := v 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := v 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have c := v 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have d := v 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have y := exclusive q l e
  have u1 := wrongSize ρ (by decide : 1 ∈ positions)
  have u3 := wrongSize ρ (by decide : 3 ∈ positions)
  have u7 := wrongSize ρ (by decide : 7 ∈ positions)
  obtain ⟨i,h,m⟩ := sourceOf q e (by decide : 4 ∈ positions) (by omega)
  have z := places q (by decide) m
  have cov := (sole q l).2.2.2.2.1
  have k := cov _ (affectedOf q.good m.1)
  have hi : i = 2 := by
    rcases (show i = 2 ∨ i = 5 by omega) with y|y
    · exact y
    rw [y] at k;exact absurd k (by decide)
  exact ⟨h,hi ▸ m⟩

theorem untouched (q : Global F 7 T) (l : F.length ≤ 79) (s : j ∈ positions)
    (z : block j = 0) (v : Seen F T j i g) : False := by
  have a := places q s v
  obtain ⟨rfl,rfl⟩ : j = 1 ∧ i = 2 := by
    have h := (show ∀ j ∈ positions, block j = 0 → j = 0 ∨ j = 1 by decide) _ s z
    omega
  obtain ⟨h,b⟩ := needFour q l
  obtain ⟨_,_,_,_,_,_,_,_,_,x,y,d,_⟩ := sole q l
  have V : (2,g) ∈ arrivals F 2 := v.1
  have B : (2,h) ∈ arrivals F 2 := b.1
  rw [d] at V B
  have eq : g = h := congrArg Prod.snd ((List.mem_singleton.mp V).trans (List.mem_singleton.mp B).symm)
  subst h
  obtain ⟨m,t,_⟩ := arrival.mp v.1
  have M : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have N : val g ∉ stage F := nonstage t
  have A := q.part (by decide : 2 ∈ positions) M N (used t)
  have C := q.light s M N v.2.1 v.2.2
  have D := q.light (by decide : 4 ∈ positions) M N b.2.1 b.2.2
  have E : Lens.window 2 &&& Lens.window 1 &&& Lens.window 4 = 0 := by decide
  have H : val g = 0 ∨ val g = T := by
    unfold EitherZero Flow.rest at A;unfold seeAt at A C D;bv_decide
  exact H.elim (Flow.nonzero q.good t) (fun eq => N (eq.symm ▸ q.st))

theorem lit (q : Global F 7 T) (s : j ∈ positions) (z : block j = 0) : seeAt j T ≠ 0 := by
  have k := (show ∀ j ∈ positions, block j = 0 → Portals.view j 7 by native_decide) _ s z
  rw [viewLaw s q.pos q.lane,if_pos k];exact q.ne

theorem isolated (q : Global F 7 T) (l : F.length ≤ 79) (s : j ∈ positions)
    (z : block j = 0) (a : i ∈ positions) (ne : block i ≠ 0)
    (m : x ∈ wires F) (u : usedAt F i x) (v : usedAt F j x) : x ∈ stage F := by
  let P := fun y => usedAt F i y → usedAt F j y → y ∈ stage F
  suffices P x from this u v
  apply ancestors (P:=P) q.good.ok.1 _ _ m
  · exact fun _ d _ _ _ => (stageInfo q.good.fr).1 d
  intro g h b c d f
  apply Classical.byContradiction;intro n
  obtain ⟨t1,t2⟩ := q.good.closed _ h _ a d
  obtain ⟨v1,v2⟩ := q.good.closed _ h _ s f
  have h1 := b t1 v1
  have h2 := c t2 v2
  have ym : val g ∈ wires F := tailVal (List.mem_map_of_mem h)
  have j1 := q.light s ym n f (lit q s z)
  by_cases r : seeAt i (val g) = val g
  · have w := Flow.overlap a s (by omega) j1
    rw [r] at w
    exact n (keepAll h h1 h2 w q.good.ok.1 q.good.fr)
  have e := (sole q l).2.2.2.2.1 _ (known q.good a ym n d r)
  have y := charged a d n
  rw [place,if_neg (fun t => by
    have w : i = 1 ∨ i = 4 := by simpa [dropHigh] using t.1
    rcases w with rfl|rfl <;> exact absurd e (by decide))] at y
  apply untouched q l s z (i:=i) (g:=g)
  refine ⟨arrival.mpr ⟨h,y,rfl,?_⟩,f,lit q s z⟩
  change Flow.incoming F i g ≠ 0
  rw [Flow.incoming,rawIn,rawIn,if_pos h1,if_pos h2]
  unfold Flow.rest;unfold seeAt val at r;unfold seeAt;bv_decide
end Bridge

end
end MC.Cut.Strip.Fold
