import ZoneTwo
import ZoneSeven
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
open Twelve

theorem rightThird (p : Local F) (small : delta F 4 ≤ 1)
    (near : book 4 (stage F) ∈ Back.nearSet) :
    11 ≤ (F.filter active3).length := by
  obtain ⟨A,w,_,u,b⟩ := replay3 p (List.Subset.refl _) p.ok.1
  have sealA : Sealed (wires A) A := fun g m _ =>
    ⟨allWires w m (by simp [eqn]),allWires w m (by simp [eqn])⟩
  obtain ⟨L,k,n,h⟩ := compress w sealA
  have t : A.filter (region (wires A)) = A.filter (fun g => low (val g) != 0) := by
    apply List.filter_congr
    intro g m
    have d : val g ∈ wires A := tailVal (List.mem_map_of_mem m)
    simp [region,d]
  rw [area,t] at n
  let f : Mask → V := fun x => Twelve.pack (image x)
  have ext (x : Mask) (m : x ∈ wires F) (e : insideZone 3 x) : Known L (f x) := by
    by_cases z : image x = 0
    · unfold f;rw [z];exact .inl (by decide)
    exact h _ (u _ m e z) (u _ m e z)
  have o : Right.got L := by
    intro v m
    have y : Twelve.fixed = (primary (col 3)).map (fun x => Twelve.pack (image x)) := by native_decide
    rw [y] at m
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp m
    exact ext _ (output3 p l).1 (output3 p l).2
  obtain ⟨Q,d,r,l⟩ := insideRun p (j:=4) (by decide)
  have v := Right.firstCap (stage F) 4 (.inr rfl) (size F 4) small
  have lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y := by
    intro x y;unfold f;rw [imageXor,linearPack]
  apply Nat.le_trans (Right.forceEleven (j:=4) (I:=stage F) (.inr rfl) k o lin
    (by decide) (by unfold Right.targets f;native_decide) _ _ near d r (by omega)) (by omega)
  · intro x m nz
    rcases List.mem_cons.mp m with rfl|s
    · exact (nz (nib0 4)).elim
    have y := (boxInfo (stage F) 4 F).2.1
    rw [if_pos (by decide)] at y
    rcases y _ (List.mem_filter.mp s).1 with a|a
    · have pure := (stageInfo p.fr).2.2.1 _ a 4 (by decide) nz
      refine ⟨pure,a,?_⟩
      unfold localTo stripe at pure
      unfold f image Twelve.pack stripe V;bv_decide
    rw [(freeAt (j:=4) (.inr rfl)).2.1] at a
    exact (nz (vanish (by decide) a)).elim
  intro x m zero
  rcases List.mem_cons.mp m with rfl|s
  · exact .inl (by decide)
  obtain ⟨a,c⟩ := List.mem_filter.mp s
  apply ext
  · rcases (boxInfo (stage F) 4 F).2.2 _ a with y|⟨g,q,rfl,_⟩
    · exact (stageInfo p.fr).2.1 y
    exact tailVal (List.mem_map_of_mem q)
  apply beq_iff_eq.mpr
  have e := beq_iff_eq.mp c
  rw [show footprint 4 = 0x98989898 by decide] at e
  rw [show footprint 3 = 0x8c8c8c8c by decide]
  unfold nib at zero;bv_decide
end MC.Cut.Strip.Zones
