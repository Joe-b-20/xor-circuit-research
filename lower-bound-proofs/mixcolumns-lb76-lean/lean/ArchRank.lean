import ArchArms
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
theorem someArrival (p : Valid F) (l : F.length ≤ 87) : ∃ r a, a ∈ arrivals F r := by
  have v : 0 < repeats F := by
    have := Trail.pressure p
    have := Routes.balance F
    omega
  obtain ⟨r,u⟩ := List.exists_mem_of_length_pos (Lens.anyBad p v)
  obtain ⟨i,j,h,k,_,a⟩ := originIn p (r:=r) (of_decide_eq_true (List.mem_filter.mp u).2)
  exact ⟨r,(j,h),(fromEntry p (r:=r) (a:=(j,h)) (t:=i) (entryMem.mpr ⟨a,k⟩)).1⟩

theorem planeTwo (p : Valid F) (l : F.length ≤ 82)
    (a : t ∈ positions) (b : w ∈ positions) (m : localTo t X) (n : localTo w Y)
    (nt : t ≠ 7) (nw : w ≠ 7) (z : InPlane F X Y) :
    2 ≤ (F.filter (zeroGate F X Y)).length := by
  apply Nat.le_of_not_gt;intro k
  obtain ⟨r,d,h⟩ := someArrival p (by omega)
  obtain ⟨st,g⟩ := fewFree p z (by omega) h
  have n0 : signal F d ≠ 0 := (arrival.mp h).2.2.2
  obtain ⟨i,v,li⟩ := laneStage p st n0
  have e : nib 7 (signal F d) = 0 := by
    have x := otherNib a (by decide : 7 ∈ positions) nt m
    have y := otherNib b (by decide : 7 ∈ positions) nw n
    rcases z _ _ h with eq|eq|eq|eq <;> rw [eq] <;> simp [nib0,nibXor,x,y]
  have o : i ≠ 7 := by
    intro hi;subst i
    have y := MC.Cut.extract 7 v (signal F d) 0 (e.trans (nib0 7).symm)
    exact n0 (by simpa [show signal F d &&& stripe 7 = signal F d from li] using y)
  have u : Global F i (signal F d) := ⟨p,st,v,li,n0,g⟩
  have := u.ordinary o
  omega

theorem ordinary80 (p : Valid F) (a : t ∈ positions) (b : w ∈ positions)
    (m : localTo t X) (n : localTo w Y) (x : X ∈ stage F) (y : Y ∈ stage F)
    (nx : X ≠ 0) (ny : Y ≠ 0) (nt : t ≠ 7) (nw : w ≠ 7) (z : InPlane F X Y) :
    80 ≤ F.length := by
  by_cases eq : X = Y
  · subst Y
    have g : Global F t X := by
      refine ⟨p,x,a,m,nx,?_⟩
      intro i d h
      have n0 : signal F d ≠ 0 := (arrival.mp h).2.2.2
      rcases z _ _ h with e|e|e|e
      · contradiction
      · exact e
      · exact e
      exact (n0 (by simpa using e)).elim
    have := g.ordinary nt;omega
  apply Nat.le_of_not_gt;intro h
  have u := planeTwo p (by omega) a b m n nt nw z
  have := planeBound p a b m n x y nx ny eq nt nw z
  omega
end Bridge

end
end MC.Cut.Strip.Fold
