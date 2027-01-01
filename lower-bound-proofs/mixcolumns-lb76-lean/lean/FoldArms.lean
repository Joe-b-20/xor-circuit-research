import FoldPlane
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
variable {w : Nat} {X Y : Mask}
open Classical

def readsMask (g : Gate) (T : Mask) := g.1 = T ∨ g.2 = T
def chargedArms (F : List Gate) (T : Mask) := F.filter fun g =>
  decide (val g ∉ stage F ∧ readsMask g T)

theorem armsTwo (b : Band F r t X) (p : Valid F) : 2 ≤ (chargedArms F X).length := by
  have k : Ripple.InStripe F r t := fun a h => by rw [b.imports _ h];exact b.lane
  have nd : ((arrivals F r).map Prod.snd).Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ h _ n y => Ripple.noDuplicate p b.pos k h n y)
  rw [←b.count,←List.length_map (f:=Prod.snd)]
  apply subLen nd
  intro g m
  obtain ⟨⟨i,h⟩,y,rfl⟩ := List.mem_map.mp m
  exact List.mem_filter.mpr ⟨(arrival.mp y).1,decide_eq_true
    ⟨nonstage (arrival.mp y).2.1,(b.arm p y).imp And.left And.left⟩⟩

theorem commonArm (e : X ≠ Y) (a : g ∈ chargedArms F X) (d : g ∈ chargedArms F Y) :
    val g = X ^^^ Y := by
  have h := (of_decide_eq_true (List.mem_filter.mp a).2).2
  have k := (of_decide_eq_true (List.mem_filter.mp d).2).2
  unfold readsMask at h k;unfold val;bv_decide

theorem secondArm (b : Band F r t X) (p : Valid F) (g : Gate) :
    ∃ h ∈ chargedArms F X, h ≠ g := by
  apply Classical.byContradiction;intro z
  have h : chargedArms F X ⊆ [g] := by
    intro h m;rw [List.mem_singleton]
    exact Classical.byContradiction fun e => z ⟨h,m,e⟩
  have y := subLen ((gatesND p.fr).filter _) h
  have := armsTwo b p;change (chargedArms F X).length ≤ 1 at y;omega

theorem afterCommon (b : Band F r t X) (c : Band F s w Y) (p : Valid F)
    (n : X ≠ Y) (a : (i,g) ∈ arrivals F r) (d : g ∈ chargedArms F Y) :
    ∃ h ∈ F.filter (zeroGate F X Y), h ∉ chargedArms F X ∧ h ∉ chargedArms F Y := by
  have m : g ∈ F := (arrival.mp a).1
  have v : i ∈ usesAt F g := (arrival.mp a).2.1
  have u : g ∈ chargedArms F X := List.mem_filter.mpr ⟨m,decide_eq_true
    ⟨nonstage v,(b.arm p a).imp And.left And.left⟩⟩
  have eq := commonArm n u d
  have k : Flow.rest i (val g) ≠ 0 := by
    have H : seeAt i X = 0 := by rw [←b.imports _ a];exact hidden p a
    have Z : seeAt i Y = 0 ∨ seeAt i Y = Y := by
      rw [viewLaw (List.mem_filter.mp v).1 c.pos c.lane];split <;> simp
    have one := b.ne
    unfold Flow.rest;rw [eq];unfold seeAt at H Z ⊢;bv_decide
  obtain ⟨t1,h⟩ := bitOf k
  obtain ⟨j,q⟩ := successor (a:=(i,g)) (t:=t1) p ⟨m,v,restBit.mp h⟩
  have ch : Child g j.2 := q.2.2.2.1
  have st := nonstage q.2.1
  refine ⟨j.2,List.mem_filter.mpr ⟨q.1,decide_eq_true ⟨st,?_⟩⟩,?_⟩
  · rcases ch with y|y
    · exact .inl (.inr (.inr (.inr (y.symm.trans eq))))
    exact .inr (.inl (.inr (.inr (.inr (y.symm.trans eq)))))
  have H : ¬readsMask j.2 X ∧ ¬readsMask j.2 Y := by
    have nx : val j.2 ≠ X := fun e => st (e.symm ▸ b.st)
    have ny : val j.2 ≠ Y := fun e => st (e.symm ▸ c.st)
    have X0 := b.ne;have Y0 := c.ne
    unfold Child at ch;unfold val at nx ny;unfold readsMask;bv_decide
  exact ⟨fun l => H.1 (of_decide_eq_true (List.mem_filter.mp l).2).2,
    fun l => H.2 (of_decide_eq_true (List.mem_filter.mp l).2).2⟩

theorem saveFour (p : Valid F) (b : Band F r t X) (c : Band F s w Y) (n : X ≠ Y) :
    4 ≤ (F.filter (zeroGate F X Y)).length := by
  let S := F.filter (zeroGate F X Y)
  have sx : chargedArms F X ⊆ S := by
    intro g h
    obtain ⟨m,z⟩ := List.mem_filter.mp h
    obtain ⟨a,d⟩ := of_decide_eq_true z
    exact List.mem_filter.mpr ⟨m,decide_eq_true ⟨a,d.imp (fun k => .inr (.inl k))
      (fun k => .inl (.inr (.inl k)))⟩⟩
  have sy : chargedArms F Y ⊆ S := by
    intro g h
    obtain ⟨m,z⟩ := List.mem_filter.mp h
    obtain ⟨a,d⟩ := of_decide_eq_true z
    exact List.mem_filter.mpr ⟨m,decide_eq_true ⟨a,d.imp (fun k => .inr (.inr (.inl k)))
      (fun k => .inl (.inr (.inr (.inl k))))⟩⟩
  have sub : (arrivals F r).map Prod.snd ⊆ chargedArms F X := by
    intro g m;obtain ⟨⟨i,h⟩,y,rfl⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨(arrival.mp y).1,decide_eq_true
      ⟨nonstage (arrival.mp y).2.1,(b.arm p y).imp And.left And.left⟩⟩
  by_cases z : ∃ a ∈ arrivals F r, a.2 ∈ chargedArms F Y
  · obtain ⟨⟨i,g⟩,a,y⟩ := z
    have x : g ∈ chargedArms F X := sub (List.mem_map_of_mem a)
    have e := commonArm n x y
    obtain ⟨h,u,v⟩ := secondArm b p g
    obtain ⟨k,l,m⟩ := secondArm c p g
    have ne : h ≠ k := by
      intro z;subst k;apply v
      exact sameGate p.fr (arrival.mp a).1 (List.mem_filter.mp u).1 ((commonArm n u l).trans e.symm)
    obtain ⟨q,o,d,f⟩ := afterCommon b c p n a y
    have w1 : q ≠ g := fun t => d (t.symm ▸ x)
    have w2 : q ≠ h := fun t => d (t.symm ▸ u)
    have w3 : q ≠ k := fun t => f (t.symm ▸ l)
    have nd : [q,h,k,g].Nodup := by simp [w1,w2,w3,ne,v,m]
    exact subLen nd (show [q,h,k,g] ⊆ S from by simp [show q ∈ S from o,sx u,sy l,sx x])
  have v : Ripple.InStripe F r t := fun a m => by rw [b.imports _ m];exact b.lane
  have nd : ((arrivals F r).map Prod.snd ++ chargedArms F Y).Nodup := by
    refine List.nodup_append.mpr ⟨injMapND ((slotsDistinct p).filter _)
      (fun _ h _ y k => Ripple.noDuplicate p b.pos v h y k),(gatesND p.fr).filter _,?_⟩
    intro g h q o eq;subst q
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    exact z ⟨a,m,o⟩
  have a := subLen nd (show (arrivals F r).map Prod.snd ++ chargedArms F Y ⊆ S from
    fun _ h => (List.mem_append.mp h).elim (fun m => sx (sub m)) (fun m => sy m))
  rw [List.length_append,List.length_map,b.count] at a
  have := armsTwo c p;change 4 ≤ S.length;omega

end
end MC.Cut.Strip.Fold
