import ForestCertificate
namespace MC.Cut.Strip.Fold.Triad.Straight
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
open Three95

/-- No assumption on the number of affected blocks or the routed cost. -/
structure Flat (F : List Gate) : Prop where
  ok : Routes.Valid F
  small : F.length ≤ 76
  flat : (branchBlocks F).length = 0

namespace Flat
variable (q : Flat F)
include q

theorem band (m : j ∈ affected F) : ∃ t X, Fold.Band F j t X ∧ ¬Forked F j := by
  have no : ¬(¬Single F (atBlock j) ∨ Forked F j) := by
    intro v
    have g : j ∈ branchBlocks F := List.mem_filter.mpr ⟨m,decide_eq_true v⟩
    have := List.length_pos_of_mem g
    have := q.flat
    omega
  obtain ⟨_,d,X,mx,nx,w⟩ := Fold.straightOf q.ok j no
  obtain ⟨t,a,b⟩ := laneStage q.ok mx nx
  exact ⟨t,X,⟨a,b,mx,nx,d,w⟩,fun h => no (.inr h)⟩

theorem arm (m : a ∈ arrivals F j) : Foreign F (signal F a) := by
  obtain ⟨t,X,b,_⟩ := q.band (history94.affectedOf q.ok m)
  rw [b.imports _ m]
  exact bandForeign q.ok b

theorem source (m : Foreign F X) : ∃ r t, Fold.Band F r t X ∧ ¬Forked F r := by
  obtain ⟨n,j,a,u,d⟩ := m
  obtain ⟨t,Y,b,f⟩ := q.band (history94.affectedOf q.ok u)
  rw [RankEdit.Pair.stageArm q.ok u ((b.imports _ u).symm ▸ b.st) n d,b.imports _ u]
  exact ⟨_,_,b,f⟩

theorem ordinaryTriple (bx : Fold.Band F r t X) (byy : Fold.Band F s u Y)
    (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7) (d : X ≠ Y)
    (vs : v ∈ positions) (lz : localTo v Z) (fz : Foreign F Z) (all : Vanish F X Y Z) :
    False := by
  have fx := bandForeign q.ok bx
  have fy := bandForeign q.ok byy
  apply noCheap q.small
  have save : ThreeFree F X Y Z := by
    intro ρ x y z
    have := ReaderCount.three q.ok d (bandReaders q.ok bx) (bandReaders q.ok byy) x y
    exact this
  have z := RankEdit.Pair.present q.ok fz
  by_cases h : Portals.plane X Y Z
  · obtain ⟨ρ,P,n,lin,x,y,_,b,im,fix,cost⟩ :=
      kernelPair q.ok bx tn byy.pos un byy.lane byy.st byy.ne
    have w : ρ Z = 0 := by
      rcases h with e|e|e|e <;> rw [e]
      · exact lin.zero
      · exact x
      · exact y
      rw [lin.linear,x,y];rfl
    exact closed q.ok lin b im fix (all _ lin x y w) (by omega)
  have dx : X ≠ Z := fun e => h (.inr (.inl e.symm))
  have dy : Y ≠ Z := fun e => h (.inr (.inr (.inl e.symm)))
  by_cases tu : t = u
  · subst u
    by_cases tv : t = v
    · subst v
      obtain ⟨P,b,c⟩ := allOnOneSpan q.ok ⟨fx,fy,fz,d,h⟩ bx.pos tn bx.lane
        byy.lane lz all (bandReaders q.ok bx)
      exact ⟨P,b,by omega⟩
    exact packTwo q.ok bx.pos vs tv tn vn bx.lane byy.lane lz bx.st byy.st z
      bx.ne byy.ne fz.1 d all save
  by_cases tv : t = v
  · subst v
    exact packTwo q.ok bx.pos byy.pos tu tn un bx.lane lz byy.lane bx.st z byy.st
      bx.ne fz.1 byy.ne dx (fun _ l x z y => all _ l x y z) (fun _ x z y => save _ x y z)
  by_cases uv : u = v
  · subst v
    exact packTwo q.ok byy.pos bx.pos (Ne.symm tu) un tn byy.lane lz bx.lane
      byy.st z bx.st byy.ne fz.1 bx.ne dy
      (fun _ l y z x => all _ l x y z) (fun _ y z x => save _ x y z)
  have roster : Drop.Roster F [(t,X),(u,Y),(v,Z)] := by
    refine ⟨by simp [tu,tv,uv],?_⟩
    intro w m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨bx.pos,tn,bx.lane,bx.st,bx.ne⟩
    · exact ⟨byy.pos,un,byy.lane,byy.st,byy.ne⟩
    exact ⟨vs,vn,lz,z,fz.1⟩
  obtain ⟨ρ,b,zero⟩ := roster.batch q.ok
  obtain ⟨P,bb,im,fix,cost⟩ := b.ready q.ok
  have x := zero (t,X) (by simp)
  have y := zero (u,Y) (by simp)
  have w := zero (v,Z) (by simp)
  have credit := Drop.fourEither q.ok fx fy d (bandReaders q.ok bx) (bandReaders q.ok byy) b.lin x y
  exact closed q.ok b.lin bb im fix (all _ b.lin x y w) (by simp only [List.length_cons,List.length_nil];omega)


theorem rankFour (ord : ¬UsesSeven F) :
    ∃ X Y Z W, Foreign F X ∧ Foreign F Y ∧ Foreign F Z ∧ Foreign F W ∧ Four X Y Z W := by
  obtain ⟨X,Y,Z,fx,fy,fz,d,n⟩ := RankEdit.Pair.rank77 q.ok (by have := q.small;omega)
  obtain ⟨r,t,bx,_⟩ := q.source fx
  obtain ⟨s,u,byy,_⟩ := q.source fy
  obtain ⟨k,v,bz,_⟩ := q.source fz
  have a : t ≠ 7 := by rintro rfl;exact ord ⟨_,fx,bx.lane⟩
  have b : u ≠ 7 := by rintro rfl;exact ord ⟨_,fy,byy.lane⟩
  have c : v ≠ 7 := by rintro rfl;exact ord ⟨_,fz,bz.lane⟩
  apply Classical.byContradiction;intro no
  apply q.ordinaryTriple bx byy a b c d bz.pos bz.lane fz
  intro ρ l x y z j h m
  by_cases e : Portals.plane X Y (signal F h)
  · exact gone l x y e
  have d1 : Portals.plane X Y (Z ^^^ signal F h) := by
    apply Classical.byContradiction;intro nd
    exact no ⟨_,_,_,_,fx,fy,fz,q.arm m,d,n,e,nd⟩
  have := gone l x y d1
  simpa [l.linear,z] using this

theorem noThree (ord : ¬UsesSeven F) (x y z : Mask) :
    ∃ m, Foreign F m ∧ m ∉ cube x y z := by
  obtain ⟨X,Y,Z,W,fx,fy,fz,fw,ind⟩ := q.rankFour ord
  apply Classical.byContradiction;intro no
  have all (m) (f : Foreign F m) : m ∈ cube x y z :=
    Classical.byContradiction fun h => no ⟨m,f,h⟩
  exact notThree fx.1 fy.1 ind (all _ fx) (all _ fy) (all _ fz) (all _ fw)

end Flat
#print axioms Flat.rankFour
end
end MC.Cut.Strip.Fold.Triad.Straight
