import SquarePrice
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

/-- Eight arrival occurrences cannot all be physically different if two
of the four signals lie on one ordinary stripe. -/
theorem pairCollision (q : Flat F) (n : (affected F).length ≤ 4)
    (nd : [r,s,k,i].Nodup) (bx : Fold.Band F r t X) (byy : Fold.Band F s u Y)
    (bz : Fold.Band F k v Z) (bw : Fold.Band F i v W)
    (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7)
    (tv : t ≠ v) (uv : u ≠ v) (xy : X ≠ Y) (zw : Z ≠ W) :
    let L := (arrivals F r ++ arrivals F s ++ arrivals F k ++ arrivals F i).map Prod.snd
    t ≠ u ∧ L.length = 8 ∧ ¬L.Nodup := by
  have all := q.complete n nd bx byy bz bw
  obtain ⟨ρ,l,x,y,z,w,cap⟩ := pairPrice q.ok q.small bx byy bz bw tn un vn tv uv xy zw all
  intro L
  have len : L.length = 8 := by simp [L,bx.count,byy.count,bz.count,bw.count]
  have sub : L ⊆ F.filter (freeMap F ρ) := by
    intro g m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · exact ReaderCount.member (ReaderCount.reader q.ok bx h) x
        exact ReaderCount.member (ReaderCount.reader q.ok byy h) y
      exact ReaderCount.member (ReaderCount.reader q.ok bz h) z
    exact ReaderCount.member (ReaderCount.reader q.ok bw h) w
  refine ⟨?_,len,fun d => by have := subLen d sub;split at cap <;> omega⟩
  rintro rfl
  exact noTwoPairs q.ok q.small bx byy bz bw tn vn tv xy zw all

def ThreeStripes (t u v w : Nat) : Prop :=
  [t,u,v].Nodup ∨ [t,u,w].Nodup ∨ [t,v,w].Nodup ∨ [u,v,w].Nodup

theorem Flat.atLeastThree (q : Flat F) (ord : ¬UsesSeven F) (n : (affected F).length ≤ 4) :
    ∃ r s k i t u v w X Y Z W, [r,s,k,i].Nodup ∧ Fold.Band F r t X ∧ Fold.Band F s u Y ∧
      Fold.Band F k v Z ∧ Fold.Band F i w W ∧ Four X Y Z W ∧ ThreeStripes t u v w := by
  obtain ⟨r,s,k,i,t,u,v,w,X,Y,Z,W,nd,bx,byy,bz,bw,f,tn,un,vn,wn,a,b,c,d⟩ := q.ordinary ord n
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,nd,bx,byy,bz,bw,f,?_⟩
  have all := q.complete n nd bx byy bz bw
  unfold Three95.Four Portals.plane at f
  have tu : ¬(t = u ∧ v = w) := by
    rintro ⟨rfl,rfl⟩
    exact noTwoPairs q.ok q.small bx byy bz bw tn vn (by omega) f.1 (by bv_decide) all
  have tv : ¬(t = v ∧ u = w) := by
    rintro ⟨rfl,rfl⟩
    apply noTwoPairs q.ok q.small bx bz byy bw tn un (by omega) (by bv_decide) (by bv_decide)
    intro j h m;rcases all _ _ m with e|e|e|e <;> simp [e]
  have tw : ¬(t = w ∧ u = v) := by
    rintro ⟨rfl,rfl⟩
    apply noTwoPairs q.ok q.small bx bw byy bz tn un (by omega) (by bv_decide) (by bv_decide)
    intro j h m;rcases all _ _ m with e|e|e|e <;> simp [e]
  simp [ThreeStripes]
  omega

#print axioms Flat.atLeastThree
#print axioms pairCollision
end
end MC.Cut.Strip.Fold.Triad.Straight
