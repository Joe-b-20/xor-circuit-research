import DropMixed
import SevenViews
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {s k u v r : Nat} {X Y Z : Mask}

/-- On the double-entry side, a one-stripe nonstage parent cannot feed a
nonlocal result that is active in another block, even if that other block
is allowed to hide the repeated stripe-seven signal. -/
theorem privateMix7 (q : Seven.Twin F r s u v X Y Z) (face : ¬Seven.Face r u v)
    (ks : k ∈ positions) (m : g ∈ F) (d : Mixed F id s k g) :
    ∀ j, Active F id (val g) j → block j = s := by
  obtain ⟨_,i,a,e,h,t,x,o,nx,kx,vx⟩ := d
  change ¬localTo k (seeAt i (val g)) at t
  change localTo k (seeAt i x) at kx
  change seeAt i x ≠ 0 at vx
  intro j b
  apply Classical.byContradiction;intro ne
  have diff : block i ≠ block j := fun f => ne (f.symm.trans e)
  have vy : seeAt j (val g) = val g := b.2.2 ⟨_,a,_,b.1,h,b.2.1,diff⟩
  obtain ⟨u1,u2⟩ := q.ok.closed _ m i a h
  obtain ⟨v1,v2⟩ := q.ok.closed _ m j b.1 b.2.1
  obtain ⟨w1,w2⟩ := parents q.ok m
  have wx : x ∈ wires F := by rcases o with rfl|rfl <;> assumption
  have ux : usedAt F i x := by rcases o with rfl|rfl <;> assumption
  have uj : usedAt F j x := by rcases o with rfl|rfl <;> assumption
  have vis : seeAt j x = x := by
    apply Classical.byContradiction;intro bad
    obtain ⟨z1,p1⟩ := (q.rest b.1 wx nx uj bad).resolve_right fun y => ne y.1
    by_cases f : seeAt i x = x
    · rw [f] at kx
      have l := viewLaw b.1 ks kx
      have zero : seeAt j x = 0 := by split at l <;> first | exact (bad l).elim | exact l
      have x1 : x = X := by unfold Flow.rest at p1;bv_decide
      exact nx (x1.symm ▸ q.main.st)
    have p2 := ((q.rest a wx nx ux f).resolve_left (fun z => q.rs (z.1.symm.trans e))).2
    exact face (q.dual b.1 a z1 p1 p2).1
  exact t (mixedOverlap a b.1 diff ks vis vy kx vx)
end
end MC.Cut.Strip.Fold.Triad.Drop
