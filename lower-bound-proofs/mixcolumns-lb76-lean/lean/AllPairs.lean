import LastPair
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
def zones77 : List (List Nat) :=
  [[2,5,6,7],[0,3],[0,2],[0,5],[0,6],[0,7],[2,3],[3,5],[2,3,6],[3,7]]

theorem inZones77 (p : Valid F) (h : ∃ L ∈ zones77, affected F ⊆ L) : 78 ≤ F.length := by
  obtain ⟨L,m,d⟩ := h
  simp [zones77] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := ordinary79 p d;omega
  · exact Triple.special78 p d
  · have := class02 p d;omega
  · exact class05 p d
  · exact class06 p d
  · exact last07 p d
  · have := class23 p d;omega
  · have := class35 p d;omega
  · exact last36 p d
  · exact last37 p d

theorem allPairs (p : Valid F) (m : (affected F).length ≤ 2) : 78 ≤ F.length := by
  apply inZones77 p
  have a : affected F ⊆ blocks := fun _ m => (List.mem_filter.mp m).1
  have c : ∀ i ∈ blocks, ∀ j ∈ blocks, ∃ L ∈ zones77, [i,j] ⊆ L := by native_decide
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

theorem spread77 (p : Valid F) (l : F.length ≤ 77) : 3 ≤ (affected F).length :=
  Nat.le_of_not_gt (fun v => by have := allPairs p (by omega);omega)

theorem bound94 (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 94) :
    (affected F).length = 3 ∧ (branchBlocks F).length = 0 ∧ F.length = 77 ∧
    ∃ W, Fold.Band F 2 7 W ∧ ¬Forked F 2 := by
  have := spread77 p l
  exact (Drop.classify94 history94 p l c).resolve_left (fun t => by have := t.1;omega)
#print axioms allPairs
end
end MC.Cut.Strip.Fold.Triad.Physical
