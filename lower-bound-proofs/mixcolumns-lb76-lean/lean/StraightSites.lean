import StraightChoice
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

def RepeatedSeven (F : List Gate) : Prop :=
  ∃ r s X, r ≠ s ∧ Fold.Band F r 7 X ∧ Fold.Band F s 7 X

def AllSevenSites (F : List Gate) : Prop :=
  ∃ X Y Z, Fold.Band F 2 7 X ∧ Fold.Band F 5 7 Y ∧ Fold.Band F 6 7 Z

theorem off_plane (lx : localTo 7 X) (ly : localTo 7 Y)
    (a : nib 7 Z = 0) (n : Z ≠ 0) : ¬Portals.plane X Y Z := by
  intro h
  have l : localTo 7 Z := by
    rcases h with e|e|e|e <;> rw [e]
    · simp [localTo]
    · exact lx
    · exact ly
    exact (Ripple.oneSpace 7).add lx ly
  exact Triad.nonzero (by decide : 7 ∈ positions) l n a

namespace Flat
variable (q : Flat F)
include q

theorem present (bx : Fold.Band F r t X) : r ∈ affected F ∧ ¬Forked F r := by
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
    rw [bx.count];decide)
  have h := history94.affectedOf q.ok m
  obtain ⟨_,_,_,f⟩ := q.band h
  exact ⟨h,f⟩

theorem site (bx : Fold.Band F r 7 X) : r = 2 ∨ r = 5 ∨ r = 6 := by
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
    rw [bx.count];decide)
  exact (only7 (ReaderCount.bandDistrict q.ok bx) (List.mem_filter.mp (arrival.mp m).2.1).1
    (arrival.mp m).2.2.1).2

theorem distinctSeven (rich : Supplied F) (bx : Fold.Band F r 7 X)
    (byy : Fold.Band F s 7 Y) (rs : r ≠ s) (xy : X ≠ Y) (no : ¬RankFour F) :
    AllSevenSites F := by
  have l := q.small
  apply Classical.byContradiction;intro neg
  have otherSite {t : Nat} {W : Mask} (i) (d : i ≠ r) (e : i ≠ s) (b : Fold.Band F i t W) : t ≠ 7 := by
    rintro rfl
    have a := q.site bx
    have c := q.site byy
    have f := q.site b
    have each (k) (m : k = 2 ∨ k = 5 ∨ k = 6) : ∃ z, Fold.Band F k 7 z := by
      rcases (show k = r ∨ k = s ∨ k = i by omega) with h|h|h <;> subst k
      · exact ⟨_,bx⟩
      · exact ⟨_,byy⟩
      exact ⟨_,b⟩
    obtain ⟨A,ba⟩ := each 2 (by decide)
    obtain ⟨B,bb⟩ := each 5 (by decide)
    obtain ⟨C,bc⟩ := each 6 (by decide)
    exact neg ⟨_,_,_,ba,bb,bc⟩
  obtain ⟨k,a,m,n⟩ := RankEdit.outside77 q.ok (by omega)
  obtain ⟨v,Z,bz,_⟩ := q.band (history94.affectedOf q.ok m)
  have vn : v ≠ 7 := by rintro rfl;rw [bz.imports _ m] at n;exact n bz.lane
  have fX := bandForeign q.ok bx
  have fY := bandForeign q.ok byy
  have fZ := bandForeign q.ok bz
  have z := other bx.pos bz.pos (Ne.symm vn) bz.lane
  have pZ := off_plane bx.lane byy.lane z bz.ne
  have ind : RankEdit.Pair.three F X Y Z := ⟨fX,fY,fZ,xy,pZ⟩
  have away (i) (d : i ≠ r) (e : i ≠ s) (a) (u : a ∈ arrivals F i) :
      Portals.signal F a = Z := by
    obtain ⟨t,W,bw,_⟩ := q.band (history94.affectedOf q.ok u)
    rw [bw.imports _ u]
    have tn := otherSite i d e bw
    have w := other bx.pos bw.pos (Ne.symm tn) bw.lane
    apply Classical.byContradiction;intro bad
    apply no
    exact ⟨_,_,_,_,fX,fY,fZ,bandForeign q.ok bw,xy,pZ,off_plane bx.lane byy.lane w bw.ne,
      off_plane bx.lane byy.lane (by rw [nibXor,z,w];rfl) (by bv_decide)⟩
  obtain ⟨S,b,c⟩ := twoSevenFour q.ok ind bx byy rs (q.present bx).2 (q.present byy).2
    rich bz.pos vn bz.lane away (bandReaders q.ok bz)
  have := history94.cost b
  omega

theorem cases76 (rich : Supplied F) : RankFour F ∨ RepeatedSeven F ∨ AllSevenSites F := by
  by_cases no : RankFour F
  · exact .inl no
  have rich1 : Rich F := ⟨1,.inl rfl,rich 1 (.inl rfl)⟩
  obtain ⟨r,s,X,Y,rs,bx,byy⟩ := (q.alternatives rich1).resolve_left no
  by_cases xy : X = Y
  · subst Y;exact .inr (.inl ⟨r,s,X,rs,bx,byy⟩)
  exact .inr (.inr (q.distinctSeven rich bx byy rs xy no))

end Flat
#print axioms Flat.cases76
end
end MC.Cut.Strip.Fold.Triad.Straight
