import PairSpace
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor

def num (p : Prop) : Nat := if p then 1 else 0
theorem account (q : Duo F X Y w) :
    num (seenX F X Y 3) + num (seenX F X Y 7) + num (seenY F X Y) ≤ saved F X Y := by
  let a := xTag F X Y 3
  let b := xTag F X Y 7
  let c := yTag F X Y
  let cost := fun (R : Gate → Prop) (g : Gate) => num (R g)
  have counted (R : Gate → Prop) (L : List Gate) :
      num (∃ g ∈ L, R g) ≤ (L.map (cost R)).sum := by
    induction L with
    | nil => simp [num]
    | cons g L ih =>
      rw [List.map_cons,List.sum_cons]
      by_cases h : R g
      · have u : cost R g = 1 := if_pos h
        rw [u]; unfold num;split <;> omega
      have e : (∃ v ∈ g::L, R v) ↔ ∃ v ∈ L, R v := by simp [h]
      rw [e]; omega
  have x (g : Gate) (i) (u : xTag F X Y i g) : skip F X Y g := by
    apply decide_eq_true;refine ⟨u.1,.inr ?_⟩
    exact u.2.2.2.1.imp Or.inl Or.inl
  have y (g : Gate) (u : c g) : skip F X Y g := by
    apply decide_eq_true; refine ⟨u.1,?_⟩
    exact u.2.imp id (fun t => t.imp Or.inr Or.inr)
  have point (g : Gate) (h : g ∈ F) :
      cost a g + cost b g + cost c g ≤ if skip F X Y g then 1 else 0 := by
    by_cases m : a g
    · have d : ¬b g := sep q h m
      have r : ¬c g := splitXY q m
      simp [cost,num,m,d,r,x _ _ m]
    by_cases n : b g
    · have d : ¬c g := splitXY q n
      simp [cost,num,m,n,d,x _ _ n]
    by_cases t : c g
    · simp [cost,num,m,n,t,y _ t]
    simp [cost,num,m,n,t]
  have bound (L : List Gate) (sub : L ⊆ F) :
      (L.map (cost a)).sum + (L.map (cost b)).sum + (L.map (cost c)).sum ≤
        (L.filter (skip F X Y)).length := by
    induction L with
    | nil => simp
    | cons g L ih =>
      obtain ⟨m,r⟩ := List.cons_subset.mp sub
      have v := ih r;have u := point _ m
      simp only [List.map_cons,List.sum_cons,List.filter_cons]
      split <;> rename_i h <;> simp [h] at u ⊢ <;> omega
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (counted a F) (counted b F))
    (counted c F)) (bound F (List.Subset.refl _))

end
end MC.Cut.Strip.RankEdit.Pair
