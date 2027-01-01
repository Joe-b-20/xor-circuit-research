import DropBonus
import SevenResult
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

open Seven
theorem closePaid (floor : Floor88) (b : Build [] P) (h : Paid P id) :
    88 ≤ Bundle.totalCost P :=
  floor ⟨b.wf,b.fr,b.ready,fun _ a _ m => h _ a _ m⟩

theorem sevenCase (floor : Floor88) (p : Valid F) (ind : Independent3 F)
    (c : Cases F r s 7 X) (l : F.length ≤ 77) : False := by
  obtain ⟨a,_,u,v,q,z⟩ := Seven.reduce floor p ind c l
  have op := z.cfg
  have nf := z.face
  have lin : Lin id := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  have al := q.ordered lin
  generalize ek' : shared s u v = k
  have ek := ek'.symm
  have ks : k ∈ positions := ek' ▸ keyIn s u v
  have ds : Setting F id s k := ⟨p,lin,al,ks,fun _ m d => privateMix7 q nf ks m d⟩
  obtain ⟨P,b,inc,w⟩ := start p
  obtain ⟨Q,c1,up,left,cost⟩ := q.buyLeft nf b inc
  have budget := penaltyBudget c.rich l
  have cp : Bundle.totalCost Q ≤ kept F + 5 + penalty F := by unfold leftCap at cost;split at cost <;> omega
  have si := List.Subset.trans inc up
  have e := sevenEdge q ek si left
  have via (d : Nat) (bd : Bundle.totalCost Q + d ≤ kept F + 10 + penalty F)
      (plan : ∃ R, Build [] R ∧ top Q ⊆ top R ∧ Covered F id s k R ∧
        Bundle.totalCost R ≤ Bundle.totalCost Q + d) : False := by
    obtain ⟨R,h,j,o,v1⟩ := plan
    obtain ⟨S,c2,_,pay,bill⟩ := ds.getPaid h (fun _ m => j (si m)) (e.lift j) o (noExc op ek)
    have := closePaid floor c2 pay;omega
  have cf : s = 2 ∨ (s = 5 ∧ k = 4) ∨ ((s = 0 ∨ s = 3 ∨ s = 7) ∧ k = 7) := by
    have z1 := eligible op ek
    simp [configs] at z1;omega
  have high (big : 6 ≤ (mix F id s k).length) (un : ¬(s = 0 ∨ s = 3)) : False := by
    obtain ⟨R,h,_,pay,bill⟩ := ds.trimCost c1 (fun _ m => si m) e
    obtain ⟨S,c2,_,all,fee⟩ := restoreId h op ek pay
    rw [if_neg un] at fee
    have := closePaid floor c2 all;omega
  rcases cf with two|⟨five,rfl⟩|⟨opts,rfl⟩
  · by_cases small : (mix F id s k).length ≤ 5
    · have ne : r ≠ 2 := fun o => q.rs (o.trans two.symm)
      simp [leftCap,ne] at cost
      apply via 6 (by omega)
      obtain ⟨R,h,j,_,o,n⟩ := buyMixAny (s:=s) p lin al ks c1 0
      exact ⟨R,h,j,o,by omega⟩
    exact high (by omega) (by omega)
  · by_cases small : (mix F id s 4).length ≤ 3
    · exact via 5 (by omega) (buyMixThree ds c1 small)
    obtain ⟨R,h,_,pay,bill⟩ := ds.trimCost c1 (fun _ m => si m) e
    obtain ⟨S,c2,_,all,fee⟩ := restorePrev h op ek five pay
    have := closePaid floor c2 all;omega
  by_cases small : (mix F id s 7).length ≤ 5
  · exact via 5 (by omega) (buyMixFive p lin al ks c1 (q.has7 floor l ek si) small)
  by_cases paired : s = 0 ∨ s = 3
  · obtain ⟨U,bu,up1,lu,cap,deal⟩ := q.leftDeal nf paired b inc
    have st := List.Subset.trans inc up1
    have ed := sevenEdge q ek st lu
    have trimBound : ∃ R, Build [] R ∧ Trimmed R id s 7 ∧ Bundle.totalCost R + 2 ≤ F.length + penalty F := by
      rcases deal with low|⟨g,mg,n,nm,only,ready⟩
      · obtain ⟨R,h,_,out,bill⟩ := ds.trimCost bu (fun _ m => st m) ed
        exact ⟨R,h,out,by omega⟩
      obtain ⟨R,h,out,bill⟩ := ds.bonusCost bu (fun _ m => st m) ed mg n nm only ready
      exact ⟨R,h,out,by omega⟩
    obtain ⟨R,h,out,bill⟩ := trimBound
    obtain ⟨S,c2,_,all,fee⟩ := restoreId h op ek out
    rw [if_pos paired] at fee
    have := closePaid floor c2 all;omega
  exact high (by omega) paired

end
end MC.Cut.Strip.Fold.Triad.Drop
