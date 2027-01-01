import ArchFloor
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
theorem nextArm (b : Band F r t X) (c : Uniform F s w Y) (p : Valid F)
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

theorem twoExtraArms (p : Valid F) (b : Band F r t X) (c : Uniform F s w Y) (n : X ≠ Y) :
    2 + (chargedArms F Y).length ≤ (F.filter (zeroGate F X Y)).length := by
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
    have outside : h ∉ chargedArms F Y := by
      intro l;apply v
      exact sameGate p.fr (arrival.mp a).1 (List.mem_filter.mp u).1 ((commonArm n u l).trans e.symm)
    obtain ⟨q,o,d,f⟩ := nextArm b c p n a y
    have w : q ≠ h := fun t => d (t.symm ▸ u)
    have nd : (q :: h :: chargedArms F Y).Nodup :=
      List.nodup_cons.mpr ⟨by simp [w,f],List.nodup_cons.mpr ⟨outside,(gatesND p.fr).filter _⟩⟩
    have l := subLen nd (show q :: h :: chargedArms F Y ⊆ S from
      List.cons_subset.mpr ⟨o,List.cons_subset.mpr ⟨sx u,sy⟩⟩)
    rw [List.length_cons,List.length_cons] at l
    change 2 + (chargedArms F Y).length ≤ S.length;omega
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
  change 2 + (chargedArms F Y).length ≤ S.length;omega
end Bridge

end
end MC.Cut.Strip.Fold
