import StraightSeven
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

def RankFour (F : List Gate) : Prop :=
  ∃ X Y Z W, Foreign F X ∧ Foreign F Y ∧ Foreign F Z ∧ Foreign F W ∧ Four X Y Z W

def TwoSeven (F : List Gate) : Prop :=
  ∃ r s X Y, r ≠ s ∧ Fold.Band F r 7 X ∧ Fold.Band F s 7 Y

namespace Flat
variable (q : Flat F)
include q

theorem singleSeven (rich : Rich F) (bx : Fold.Band F r 7 X) (nf : ¬Forked F r)
    (one : ¬TwoSeven F) : RankFour F := by
  have fx := bandForeign q.ok bx
  have l := q.small
  have off (i j W) (b : Fold.Band F i j W) (d : i ≠ r) : j ≠ 7 := by
    rintro rfl
    exact one ⟨_,_,_,_,d,b,bx⟩
  have same {t : Nat} (A) (b : Fold.Band F r t A) : X = A := by
    obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
      rw [bx.count];decide)
    exact (bx.imports _ m).symm.trans (b.imports _ m)
  obtain ⟨Y,fy,xy⟩ := Bridge.another q.ok (by omega) fx
  obtain ⟨s,u,byy,_⟩ := q.source fy
  have un := off s u Y byy (fun e => xy (same _ (e ▸ byy)))
  obtain ⟨Z,fz,z⟩ : ∃ Z, Foreign F Z ∧ ¬Portals.plane X Y Z := by
    apply Classical.byContradiction;intro neg
    exact RankEdit.Pair.escapePlane (RankEdit.Pair.rank77 q.ok (by omega)) X Y
      (fun w h => Classical.byContradiction (fun n => neg ⟨w,h,n⟩))
  obtain ⟨k,v,bz,_⟩ := q.source fz
  have vn := off k v Z bz (fun e => z (.inr (.inl (same _ (e ▸ bz)).symm)))
  have hX := Triad.nonzero bx.pos bx.lane bx.ne
  have hY := other bx.pos byy.pos (Ne.symm un) byy.lane
  have hZ := other bx.pos bz.pos (Ne.symm vn) bz.lane
  apply Classical.byContradiction;intro no
  apply noCheap l
  apply planeSeven q.ok ⟨fx,fy,fz,xy,z⟩ bx nf rich byy bz un vn
  intro i d a m
  obtain ⟨t,W,bw,_⟩ := q.band (history94.affectedOf q.ok m)
  rw [bw.imports _ m]
  have hW := other bx.pos bw.pos (Ne.symm (off _ _ _ bw d)) bw.lane
  have fw := bandForeign q.ok bw
  have yz : Y ≠ Z := fun e => z (.inr (.inr (.inl e.symm)))
  have yzx : ¬Portals.plane Y Z X := by unfold Portals.plane;unfold Portals.plane at z;have := fx.1;bv_decide
  apply Classical.byContradiction;intro neg
  apply no
  refine ⟨_,_,_,_,fy,fz,fx,fw,yz,yzx,neg,?_⟩
  intro h
  have e : nib 7 (X ^^^ W) = 0 := by
    rcases h with e|e|e|e <;> rw [e]
    · exact nib0 _
    · exact hY
    · exact hZ
    rw [nibXor,hY,hZ];rfl
  exact hX (by simpa [nibXor,hW] using e)

theorem alternatives (rich : Rich F) : RankFour F ∨ TwoSeven F := by
  by_cases a : TwoSeven F
  · exact .inr a
  left
  by_cases u : UsesSeven F
  · obtain ⟨X,fx,l⟩ := u
    obtain ⟨r,t,b,f⟩ := q.source fx
    have e : t = 7 := by
      apply Classical.byContradiction;intro h
      exact (Triad.nonzero b.pos b.lane b.ne) (other b.pos (by decide : 7 ∈ positions) h l)
    subst t
    exact q.singleSeven rich b f a
  exact q.rankFour u
end Flat
#print axioms Flat.alternatives
end
end MC.Cut.Strip.Fold.Triad.Straight
