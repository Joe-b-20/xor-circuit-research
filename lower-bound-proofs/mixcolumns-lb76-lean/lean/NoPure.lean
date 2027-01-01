import MixAxis
import FirstMixed
import TwoSpace
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
theorem padThree (L : List Nib) (n : L.length ≤ 3) :
    ∃ a b c : Nib, nibSums L ⊆ nibSums [a,b,c] := by
  suffices r : ∃ a b c : Nib, L ⊆ [a,b,c] by
    obtain ⟨a,b,c,h⟩ := r
    exact ⟨a,b,c,nibClosure (fun _ m => nibIncl (h m))⟩
  match L with
  | [] => exact ⟨0,0,0,by simp⟩
  | [x] => exact ⟨x,0,0,by simp⟩
  | [x,y] => exact ⟨x,y,0,by simp⟩
  | [x,y,z] => exact ⟨x,y,z,List.Subset.refl _⟩
  | _::_::_::_::_ => simp at n

theorem cutFive (L : List Nib) (n : L.length ≤ 3) (F : List Gate) (i j : Nat)
    (k : ∀ v ∈ D F i j, v.extractLsb' 0 4 ∈ nibSums L) : (D F i j).length ≤ 5 := by
  obtain ⟨a,b,c,s⟩ := padThree L n
  have q : ∀ x y z : Nib,
     (MC.Side.targets.filter fun v => (nibSums [x,y,z]).contains (v.extractLsb' 0 4)).length ≤ 5 :=
    by native_decide
  have nd : MC.Side.targets.Nodup := by decide
  apply Nat.le_trans _ (q a b c)
  exact subLen (nd.filter _) (fun v m => List.mem_filter.mpr
    ⟨seedCover F i j m,List.contains_iff_mem.mpr (s (k v m))⟩)

theorem noPure (p : Valid F) (s : Triple.Pair i j) (h : (F.filter Triple.helper).length ≤ 9) :
    (P F i j).length = 0 := by
  obtain ⟨V,r,w,k⟩ := dimension p s
  by_cases a : (P F i j).length = 1
  · have := cutFive V (by omega) _ _ _ k
    have := oneNeedsSix p s a
    omega
  by_cases b : (P F i j).length = 2
  · obtain ⟨x,y,l⟩ : ∃ x y : Nib, V ⊆ [x,y] := by
      have : V.length ≤ 2 := by omega
      match V with
      | [] => exact ⟨0,0,by simp⟩
      | [x] => exact ⟨x,0,by simp⟩
      | [x,y] => exact ⟨x,y,List.Subset.refl _⟩
      | _::_::_::_ => simp at this
    have e : nibSums [x,y] ⊆ [0,x,y,x ^^^ y] := by
      have t : ∀ x y : Nib, nibSums [x,y] ⊆ [0,x,y,x ^^^ y] := by native_decide
      exact t _ _
    have v : nibSums V ⊆ nibSums [x,y] := nibClosure (fun _ m => nibIncl (l m))
    exact (MC.Side.twoSpace b (seedCover F i j) (fun t u => e (v (k t u))) (seededFree p s)).elim
  by_cases u : (P F i j).length = 0
  · exact u
  have small : V.length ≤ 1 := by omega
  obtain ⟨x,t⟩ : ∃ x : Nib, V ⊆ [x] := by
    match V with
    | [] => exact ⟨0,by simp⟩
    | [x] => exact ⟨x,List.Subset.refl _⟩
    | _::_::_ => simp at small
  have v : nibSums V ⊆ nibSums [x] := nibClosure (fun _ m => nibIncl (t m))
  have line (y : Mask) (m : y ∈ wires F) (q : nib i y ≠ 0) (d : nib j y ≠ 0) :
      nib i y = x := by
    have a := v (w y m d)
    have z : ∀ x y : Nib, y ∈ nibSums [x] → y ≠ 0 → y = x := by native_decide
    exact z x _ a q
  have t := ten p s (fun y m z d e f l r => (line y m e f).trans (line z d l r).symm)
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap
