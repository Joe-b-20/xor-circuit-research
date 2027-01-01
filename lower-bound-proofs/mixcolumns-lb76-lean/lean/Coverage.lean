import Classes
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
def zones76 : List (List Nat) :=
  [[2,5,6,7],[0,3],[0,2,5],[0,2,6],[0,7],[2,3,6],[2,3,7],[3,5,7]]

theorem inZones (p : Valid F) (h : ∃ L ∈ zones76, affected F ⊆ L) : 77 ≤ F.length := by
  obtain ⟨L,m,d⟩ := h
  simp [zones76] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := ordinary79 p d;omega
  · exact Triple.onlySpecial p d
  · exact class025 p d
  · exact class026 p d
  · exact class07 p d
  · exact class236 p d
  · exact class237 p d
  · exact class357 p d

theorem pairCover (p : Valid F) (m : (affected F).length ≤ 2) : 77 ≤ F.length := by
  apply inZones p
  have a : affected F ⊆ blocks := fun _ m => (List.mem_filter.mp m).1
  have c : ∀ i ∈ blocks, ∀ j ∈ blocks, ∃ L ∈ zones76, [i,j] ⊆ L := by native_decide
  match h : affected F with
  | [] => exact ⟨[0,3],by decide,List.nil_subset _⟩
  | [i] =>
    rw [h] at a
    have b := a List.mem_cons_self
    obtain ⟨L,n,k⟩ := c _ b _ b
    exact ⟨L,n,List.Subset.trans (by simp) k⟩
  | [i,j] =>
    rw [h] at a
    exact c _ (a List.mem_cons_self) _ (a (List.mem_cons_of_mem _ List.mem_cons_self))
  | _::_::_::_ => simp [h] at m

theorem spread76 (p : Valid F) (l : F.length ≤ 76) : 3 ≤ (affected F).length :=
  Nat.le_of_not_gt (fun v => by have := pairCover p (by omega);omega)

theorem charge95 (p : Valid F) (l : F.length ≤ 76) :
    95 ≤ routedCost F ∧ 19 + Routes.absent F ≤ Routes.repeats F := by
  have y := Triad.charge94 history94.toEarlier p (by omega)
  have t := spread76 p l
  have z : routedCost F ≠ 94 := by
    intro e
    rcases Drop.classify94 history94 p (by omega) e with ⟨q,_⟩|⟨_,_,q,_⟩ <;> omega
  have := Routes.balance F
  omega

theorem oneMore (p : Valid F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    (affected F).length = 3 ∧ (branchBlocks F).length ≤ 1 := by
  have := Trail.pressure p
  have := spread76 p l
  omega
#print axioms charge95
end
end MC.Cut.Strip.Fold.Triad.Physical
