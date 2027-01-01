import TriplePair
import DropThree
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

/-- Sharing a reader between two independent masks still forces a fourth
    saved gate, because a child of their sum cannot read either old mask. -/
theorem fourEither (p : Valid F) (fy : Foreign F Y) (fz : Foreign F Z)
    (d : Y ≠ Z) (ry : TwoReaders F Y) (rz : TwoReaders F Z)
    (lin : Lin ρ) (y : ρ Y = 0) (z : ρ Z = 0) :
    4 ≤ (F.filter (freeMap F ρ)).length := by
  have sy := RankEdit.Pair.present p fy
  have sz := RankEdit.Pair.present p fz
  by_cases both : ∃ g, NextReader F Y g ∧ NextReader F Z g
  · obtain ⟨g,u,v⟩ := both
    have sum := ReaderCount.pairVal u v d
    have kill : ρ (val g) = 0 := by rw [sum,lin.linear,y,z];rfl
    obtain ⟨k,mg,ng,ch⟩ := u.2.2.2 Z fz d.symm v.2.2.1
    have zero : freeMap F ρ k := by
      refine decide_eq_true ⟨ng,?_⟩
      rcases ch with w|w
      · exact .inl (w ▸ kill)
      exact .inr (.inl (w ▸ kill))
    have k1 : val k ≠ Y := fun e => ng (e.symm ▸ sy)
    have k2 : val k ≠ Z := fun e => ng (e.symm ▸ sz)
    have g1 : val g ≠ Y := fun e => u.2.1 (e.symm ▸ sy)
    have g2 : val g ≠ Z := fun e => u.2.1 (e.symm ▸ sz)
    have no : ¬readsMask k Y ∧ ¬readsMask k Z := by
      unfold readsMask;unfold Child at ch;unfold val at k1 k2;bv_decide
    obtain ⟨h,hy,nh⟩ : ∃ h, NextReader F Y h ∧ g ≠ h := by
      obtain ⟨a,b,ab,c,e⟩ := ry
      by_cases w : g = a
      · exact ⟨b,e,w.symm ▸ ab⟩
      exact ⟨a,c,w⟩
    obtain ⟨j,jz,nj⟩ : ∃ j, NextReader F Z j ∧ g ≠ j := by
      obtain ⟨a,b,ab,c,e⟩ := rz
      by_cases w : g = a
      · exact ⟨b,e,w.symm ▸ ab⟩
      exact ⟨a,c,w⟩
    have hj : h ≠ j := by
      intro eq;subst j
      exact nh (sameGate p.fr hy.1 u.1 (sum.trans (ReaderCount.pairVal hy jz d).symm))
    have kg : k ≠ g := fun e => no.1 (e.symm ▸ u.2.2.1)
    have kh : k ≠ h := fun e => no.1 (e.symm ▸ hy.2.2.1)
    have kj : k ≠ j := fun e => no.2 (e.symm ▸ jz.2.2.1)
    have m : k ∈ F.filter (freeMap F ρ) := List.mem_filter.mpr ⟨mg,zero⟩
    exact subLen (show [k,g,h,j].Nodup by simp [kg,kh,kj,nh,nj,hj])
      (show [k,g,h,j] ⊆ F.filter (freeMap F ρ) by
        simp [m,ReaderCount.member u y,ReaderCount.member hy y,ReaderCount.member jz z])
  obtain ⟨g,h,gh,m,o⟩ := ry
  obtain ⟨i,j,ij,r,t⟩ := rz
  have ne {g h : Gate} (q : NextReader F Y g) (w : NextReader F Z h) : g ≠ h :=
    fun eq => both ⟨g,q,eq.symm ▸ w⟩
  exact subLen (show [g,h,i,j].Nodup by simp [gh,ij,ne m r,ne m t,ne o r,ne o t])
    (show [g,h,i,j] ⊆ F.filter (freeMap F ρ) by
      simp [ReaderCount.member m y,ReaderCount.member o y,ReaderCount.member r z,ReaderCount.member t z])

end
end MC.Cut.Strip.Fold.Triad.Drop
