import RelayHybrid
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

theorem Hybrid.price (q : Hybrid F r t s w X Y f) (nf : ¬Forked F r)
    (b : Build F P) (l : (targets F r t).map (project w Y f) ⊆ top P) :
    88 + (F.filter (freeMap F (project w Y f))).length + kept F ≤
    F.length + Bundle.totalCost P + (extra (book F w) (nib w Y) f).length + globalCost (w == 7) f := by
  have a := q.right
  obtain ⟨Q,d,h,y,k⟩ := moreSupply b q.ok a.pos a.st a.lane f
  have v : Keeps (project w Y f) := by
    intro i s x m;rw [commutes a.pos a.lane f s,m]
  have z := relayPrice (B:=repairAt 8 w f) q.ok (add _ _ _) q.align
    (q.edge nf (l.trans h)) d y v (by
      intro R c i s u
      obtain ⟨K,m,n,o⟩ := undo (τ:=id) (f:=f) (t:=w) (primary (col i)) u
        (here _ _ (List.mem_cons_of_mem _ (c.cover a.st))) (fun _ _ => rfl)
      exact ⟨K,m,by simp [repairAt,n],fun _ j => o _ j⟩)
  rw [globalCount _ a.pos] at z;omega

theorem Hybrid.discount (q : Hybrid F r t s w X Y f) :
    2 ≤ (F.filter (freeMap F (project w Y f))).length := by
  apply Nat.le_trans (armsTwo q.right q.ok)
  apply subLen ((gatesND q.ok.fr).filter _)
  intro g m
  obtain ⟨l,v⟩ := List.mem_filter.mp m
  obtain ⟨n,h⟩ := of_decide_eq_true v
  refine List.mem_filter.mpr ⟨l,decide_eq_true ⟨n,?_⟩⟩
  rcases h with e|e
  · left;rw [e,q.zero]
  right;left;rw [e,q.zero]

def fee (w : Nat) (Y : Mask) := if atoms4.contains (nib w Y) then 6 else 7
theorem Band.choose (a : Band F s w Y) (p : Valid F) (d : w ≠ 7) : ∃ f : Nib, dot f (nib w Y) ∧
    (extra (book F w) (nib w Y) f).length + globalCost (w == 7) f ≤ fee w Y := by
  have m : member (book F w) (nib w Y) := by
    rw [index,spreadEq a.pos a.lane];exact List.mem_cons_of_mem _ a.st
  have n : nib w Y ≠ 0 := by
    intro z
    have y := MC.Cut.extract w a.pos Y 0 (z.trans (nib0 w).symm)
    rw [show Y &&& stripe w = Y from a.lane] at y
    exact a.ne (by simpa using y)
  rw [show (w == 7) = false by simp [d]]
  exact catalogue _ (fixes _ a.pos _ p) _ m n false

theorem atomFact : ∀ w ∈ positions, ∀ y ∈ (0:Mask)::inputs, atoms4.contains (nib w y) := by
  intro w a y b
  have z : ∀ w ∈ positions, ((0:Mask)::inputs).all (fun y => atoms4.contains (nib w y)) := by native_decide
  exact List.all_eq_true.mp (z w a) _ b

theorem oneCheap (a : Band F s w Y) (p : Valid F) (l : localTo w x) :
    CanBuy F x (9 - fee w Y) := by
  by_cases u : atoms4.contains (nib w Y)
  · rw [show 9 - fee w Y = 3 by rw [fee,if_pos u]]
    exact (basicBuy p a.pos l).1
  rw [show 9 - fee w Y = 2 by rw [fee,if_neg u]]
  by_cases k : x = stripe w
  · have out : Y ∉ (0:Mask)::inputs := fun m => u (atomFact _ a.pos _ m)
    rw [k];exact fullBuy p a.pos a.lane a.st out
  exact (basicBuy p a.pos l).2 k
theorem twoLanesSupply (p : Valid F) (a : Band F s w Y) (d : w = 1 ∨ w = 2)
    (n : I.length ≤ 2) (l : ∀ x ∈ I, localTo 1 x ∨ localTo 2 x) :
    ∃ Q, Build F Q ∧ I ⊆ top Q ∧ Bundle.totalCost Q + fee w Y ≤ kept F + 12 := by
  obtain ⟨P,b,v⟩ := beginBuild p
  have e : fee w Y ≤ 7 := by unfold fee;split <;> decide
  by_cases u : Together I
  · obtain ⟨Q,c,g,h⟩ := buyPair b n u
    exact ⟨Q,c,g,by omega⟩
  have pair : ∃ x y, I ⊆ [x,y] ∧ localTo w x ∧ singleLane y := by
    revert n l u
    match I with
    | [] => exact fun _ _ z => (z ⟨1,by decide,by simp⟩).elim
    | [x] =>
      intro _ h z
      rcases h x (by simp) with k|k
      · exact (z ⟨1,by decide,by simpa [localTo] using k⟩).elim
      exact (z ⟨2,by decide,by simpa [localTo] using k⟩).elim
    | [x,y] =>
      intro _ h z
      rcases h x (by simp) with k|k <;> rcases h y (by simp) with m|m
      · exact (z ⟨1,by decide,by simp [show x &&& stripe 1 = x from k,show y &&& stripe 1 = y from m]⟩).elim
      · rcases d with rfl|rfl
        · exact ⟨x,y,List.Subset.refl _,k,laneOf (by decide : 2 ∈ positions) m⟩
        exact ⟨y,x,by simp,m,laneOf (by decide : 1 ∈ positions) k⟩
      · rcases d with rfl|rfl
        · exact ⟨y,x,by simp,m,laneOf (by decide : 2 ∈ positions) k⟩
        exact ⟨x,y,List.Subset.refl _,k,laneOf (by decide : 1 ∈ positions) m⟩
      exact (z ⟨2,by decide,by simp [show x &&& stripe 2 = x from k,show y &&& stripe 2 = y from m]⟩).elim
    | _::_::_::_ => intro n;simp at n
  obtain ⟨x,y,g,h,k⟩ := pair
  obtain ⟨Q,c,_,m,r⟩ := (oneCheap a p h).use b
  obtain ⟨R,z,o,j,u⟩ := supplyOne c k
  exact ⟨R,z,g.trans (by simp [o m,j]),by omega⟩


end
end MC.Cut.Strip.Fold
