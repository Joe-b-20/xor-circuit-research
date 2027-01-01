import StraightTriple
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

namespace Flat
variable (q : Flat F)
include q

theorem complete (count : (affected F).length ≤ 4) (nd : [r,s,k,i].Nodup)
    (bx : Fold.Band F r t X) (byy : Fold.Band F s u Y) (bz : Fold.Band F k v Z)
    (bw : Fold.Band F i w W) : ∀ j, ∀ a ∈ arrivals F j, signal F a = X ∨
      signal F a = Y ∨ signal F a = Z ∨ signal F a = W := by
  intro j a m
  have sub : [r,s,k,i] ⊆ affected F := by
    simp [(q.present bx).1,(q.present byy).1,(q.present bz).1,(q.present bw).1]
  have h : j ∈ [r,s,k,i] := by
    apply Classical.byContradiction;intro n
    have b := subLen (List.nodup_cons.mpr ⟨n,nd⟩)
      (List.cons_subset.mpr ⟨history94.affectedOf q.ok m,sub⟩)
    change 5 ≤ _ at b;omega
  simp at h
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl (bx.imports _ m)
  · exact .inr (.inl (byy.imports _ m))
  · exact .inr (.inr (.inl (bz.imports _ m)))
  exact .inr (.inr (.inr (bw.imports _ m)))

theorem fourBands (ind : RankFour F) :
    ∃ r s k i t u v w X Y Z W, [r,s,k,i].Nodup ∧ Fold.Band F r t X ∧ Fold.Band F s u Y ∧
      Fold.Band F k v Z ∧ Fold.Band F i w W ∧ Four X Y Z W := by
  obtain ⟨X,Y,Z,W,fx,fy,fz,fw,h⟩ := ind
  obtain ⟨r,t,bx,_⟩ := q.source fx
  obtain ⟨s,u,byy,_⟩ := q.source fy
  obtain ⟨k,v,bz,_⟩ := q.source fz
  obtain ⟨i,w,bw,_⟩ := q.source fw
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,?_,bx,byy,bz,bw,h⟩
  have apart {r s t u : Nat} {A B : Mask} (a : Fold.Band F r t A) (b : Fold.Band F s u B)
      (n : A ≠ B) : r ≠ s := by
    rintro rfl
    obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
      rw [a.count];decide)
    exact n ((a.imports _ m).symm.trans (b.imports _ m))
  unfold Three95.Four Portals.plane at h
  simp [apart bx byy h.1,apart bx bz (by bv_decide),apart bx bw (by bv_decide),
    apart byy bz (by bv_decide),apart byy bw (by bv_decide),apart bz bw (by bv_decide)]

theorem ordinary (ord : ¬UsesSeven F) (count : (affected F).length ≤ 4) :
    ∃ r s k i t u v w X Y Z W, [r,s,k,i].Nodup ∧ Fold.Band F r t X ∧ Fold.Band F s u Y ∧
      Fold.Band F k v Z ∧ Fold.Band F i w W ∧ Four X Y Z W ∧
      t ≠ 7 ∧ u ≠ 7 ∧ v ≠ 7 ∧ w ≠ 7 ∧
      ¬(t = u ∧ t = v) ∧ ¬(t = u ∧ t = w) ∧ ¬(t = v ∧ t = w) ∧ ¬(u = v ∧ u = w) := by
  obtain ⟨r,s,k,i,t,u,v,w,X,Y,Z,W,nd,bx,byy,bz,bw,f⟩ := q.fourBands (q.rankFour ord)
  have no {r t : Nat} {X : Mask} (b : Fold.Band F r t X) : t ≠ 7 := by
    rintro rfl;exact ord ⟨_,bandForeign q.ok b,b.lane⟩
  have tn := no bx;have un := no byy;have vn := no bz;have wn := no bw
  have all := q.complete count nd bx byy bz bw
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,nd,bx,byy,bz,bw,f,tn,un,vn,wn,?_,?_,?_,?_⟩
  · rintro ⟨rfl,rfl⟩;exact threeOnOne q.ok q.small bx byy bz bw tn wn f all
  · rintro ⟨rfl,rfl⟩
    apply threeOnOne q.ok q.small bx byy bw bz tn vn
    · unfold Three95.Four Portals.plane at f ⊢;bv_decide
    intro j a m;rcases all _ _ m with e|e|e|e <;> simp [e]
  · rintro ⟨rfl,rfl⟩
    apply threeOnOne q.ok q.small bx bz bw byy tn un
    · have hy := byy.ne;have hx := bx.ne;unfold Three95.Four Portals.plane at f ⊢;bv_decide
    intro j a m;rcases all _ _ m with e|e|e|e <;> simp [e]
  rintro ⟨rfl,rfl⟩
  apply threeOnOne q.ok q.small byy bz bw bx un tn
  · have hy := byy.ne;have hx := bx.ne;unfold Three95.Four Portals.plane at f ⊢;bv_decide
  intro j a m;rcases all _ _ m with e|e|e|e <;> simp [e]

end Flat
#print axioms Flat.ordinary
end
end MC.Cut.Strip.Fold.Triad.Straight
