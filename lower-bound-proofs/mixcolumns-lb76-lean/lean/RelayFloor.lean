import RelayBuy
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
theorem pairAlternate (p : Valid F) (h : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r t X) (c : Band F s w Y) (j : ¬Forked F r)
    (k : alternate r t s w) : 78 ≤ F.length := by
  obtain ⟨rfl,rfl,d,_⟩ := k
  have y : w ≠ 7 := by omega
  obtain ⟨f,u,v⟩ := c.choose p y
  have a : Hybrid F 2 7 s w X Y f :=
    ⟨p,b,c,h,offCorner (.inr ⟨rfl,rfl⟩),Ne.symm y,u⟩
  have n : ((targets F 2 7).map (project w Y f)).length ≤ 2 := by
    rw [List.length_map];exact Nat.le_trans (a.zone.count j) (Nat.le_of_eq b.count)
  obtain ⟨Q,z,l,m⟩ := twoLanesSupply p c d n (fun _ x => a.lanes x)
  have := a.price j z l
  have := a.discount
  omega

theorem noBranch (z : SplitCase F) (h : r ∈ affected F) : ¬Forked F r := by
  obtain ⟨_,_,_,_,_,_,_,v,_⟩ := (z.2 r h).1
  exact v

theorem splitBound (p : Valid F) (a : SevenSplit F) : 78 ≤ F.length := by
  obtain ⟨z,_,r,s,t,w,X,Y,h,b,c,d,m,_⟩ := a
  have l : ∀ i ∈ affected F, i = r ∨ i = s := by simp [h]
  have j := noBranch z (show r ∈ affected F by simp [h])
  have k := noBranch z (show s ∈ affected F by simp [h])
  rcases geometry22 _ m with u|u|u|u
  · exact Nat.le_trans (by decide : 78 ≤ 79) (pairDirect p l b c d j k u)
  · exact Nat.le_trans (by decide : 78 ≤ 79)
      (pairDirect p (fun _ e => (l _ e).symm) c b (Ne.symm d) k j u)
  · exact pairAlternate p l b c j u
  exact pairAlternate p (fun _ e => (l _ e).symm) c b k u

theorem floor78 (p : Valid F) (v : routedCost F ≤ 92) : 78 ≤ F.length := by
  apply Nat.le_of_not_gt;intro h
  exact (Nat.not_le_of_gt h) (splitBound p (final92 p (by omega) v).2)

theorem below78 (p : Valid F) (l : F.length ≤ 77) :
    93 ≤ routedCost F ∧ 16 + Routes.absent F ≤ repeats F := by
  have k : 93 ≤ routedCost F := Nat.le_of_not_gt fun h => by
    have := floor78 p (by omega);omega
  have := Routes.balance F;omega

end
end MC.Cut.Strip.Fold
