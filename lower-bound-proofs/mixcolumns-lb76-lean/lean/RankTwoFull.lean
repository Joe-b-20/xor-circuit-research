import RankTwoCheck
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j : Nat} {x y z : Mask}

namespace Slice
open MC.Side (Val)
theorem noSeal (p : Valid F) (s : Triple.Pair i j) (S R : List Nib) (m : S ∈ spaces)
    (b : ∀ g ∈ M F i j, nib i (val g) ∈ S)
    (k : blockedAt (MC.Side.targets ++ P F i j) S R) : False := by
  simp only [blockedAt,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true',
    List.all_eq_true,Bool.or_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨zero,add⟩,init⟩,inside⟩,mix⟩,step⟩,bad⟩ := k
  have h := spaceClosed p s S R _ b (valid S m).1 zero add (fun _ v => init _ v)
    (fun x v u => (inside x v).resolve_left (by simp [u]))
    (fun x v u => (mix x v).resolve_left (by simp [u]))
    (fun x v y w u => (step x v y w).resolve_left (by simp [u]))
  have imp (Y : List Val) (h : MC.Side.targets ⊆ Y) (z : MC.Side.targets.all Y.contains = false) : False := by
    have t : MC.Side.targets.all Y.contains = true := List.all_eq_true.mpr (fun _ v => List.contains_iff_mem.mpr (h v))
    rw [t] at z; contradiction
  exact imp _ h bad

theorem twoFull (p : Valid F) (s : Triple.Pair i j) (u : (P F i j).length = 2)
    (V : List Nib) (coverV : ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V) : 4 ≤ V.length := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨a,b,c,v⟩ := padThree V (by omega)
  obtain ⟨S,m,t⟩ := cover a b c
  have bound : ∀ g ∈ M F i j, nib i (val g) ∈ S := fun g m => t (v (coverV _ m))
  obtain ⟨x,y,e⟩ : ∃ x y, P F i j = [x,y] := by
    generalize P F i j = L at *
    match L with
    | [x,y] => exact ⟨x,y,rfl⟩
    | [] | [_] | _::_::_::_ => simp at u
  have w := seededFree p s
  rw [e] at w
  have inc : MC.Side.TwoBlock.required x y ⊆ D F i j := by
    intro t h
    obtain ⟨r,q⟩ := List.mem_filter.mp h
    apply Classical.byContradiction
    intro n
    exact MC.Side.TwoBlock.impossible (R:=[t]) (seedCover F i j)
      (by simpa using And.intro n (And.intro r q)) w List.mem_cons_self
  have small : ∀ t ∈ MC.Side.TwoBlock.required x y, t.extractLsb' 0 4 ∈ S := by
    intro t h
    rcases seedLow _ (inc h) with ⟨g,d,k⟩|⟨g,d,h,f,_,k⟩
    · rw [←k];exact bound g d
    rw [←k];exact (valid S m).1 _ (bound g d) _ (bound h f)
  have nd : (MC.Side.TwoBlock.required x y).Nodup :=
    (show MC.Side.targets.Nodup by decide).filter _
  have d := Nat.le_trans (subLen nd (fun _ h => List.mem_filter.mpr
    ⟨(List.mem_filter.mp h).1,List.contains_iff_mem.mpr (small _ h)⟩)) (valid S m).2
  have z := (Bool.or_eq_true_iff.mp (checked x y)).resolve_left (by simp [Nat.not_lt.mpr d])
  have h := List.all_eq_true.mp z _ m
  have o : ((MC.Side.TwoBlock.required x y).all fun t => S.contains (t.extractLsb' 0 4)) = true :=
    List.all_eq_true.mpr fun t u => List.contains_iff_mem.mpr (small t u)
  rw [←e] at h
  rcases Bool.or_eq_true_iff.mp h with r|r
  · exact noSeal p s S S m bound ((Bool.or_eq_true_iff.mp r).resolve_left (by simp only [o];decide))
  exact noSeal p s S _ m bound r

end Slice
end
end MC.Cut.Strip.Fold.Triad.TwoGap

