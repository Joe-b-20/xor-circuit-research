import CoreDensity
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {C : Nat → Bool} {d : Rate}

theorem lessSide (z : 0 < countBad F (side B (complement C))) :
    sizeOfSet (side B C) < sizeOfSet B := by
  obtain ⟨i,m⟩ := List.exists_mem_of_length_pos z
  obtain ⟨a,t⟩ := List.mem_filter.mp m
  have y : i ∈ blocks.filter (side B (complement C)) := List.mem_filter.mpr ⟨(List.mem_filter.mp a).1,t⟩
  have := List.length_pos_of_mem y
  have := (splitList blocks B C (fun _ => 0)).2
  unfold sizeOfSet;omega

theorem properSum (p : Valid F) (h : Dense F d k B) (z : sizeOfSet C < sizeOfSet B) :
    forced F C + (if 0 < countBad F C then 1 else 0) ≤ regional C (toll F d k) := by
  split
  next a => exact h.tight C z a
  next a => rw [forceClean p (Nat.eq_zero_of_not_pos a)];omega

theorem denseCut (p : Valid F) (h : Dense F d k B)
    (l : sizeOfSet (side B C) < sizeOfSet B)
    (r : sizeOfSet (side B (complement C)) < sizeOfSet B) :
    (if 0 < countBad F (side B C) then 1 else 0) +
      (if 0 < countBad F (side B (complement C)) then 1 else 0) +
      (forced F B - regional B (toll F d k)) ≤ (F.filter (across F B C)).length := by
  have x := properSum p h l
  have y := properSum p h r
  have j := crossCount p B C
  have e := h.enough
  have w := (splitList blocks B C (toll F d k)).1
  unfold regional at x y e ⊢
  omega

theorem twoShared (p : Valid F) (h : Dense F d k B)
    (x : 0 < countBad F (side B C)) (y : 0 < countBad F (side B (complement C))) :
    2 + (forced F B - regional B (toll F d k)) ≤ (F.filter (across F B C)).length := by
  have j := lessSide (F:=F) (C:=complement C) (B:=B) (by rw [show complement (complement C) = C by funext i;simp [complement]];exact x)
  have v := denseCut p h (lessSide y) j
  rw [if_pos x,if_pos y] at v
  exact v

/-- All copies charged to a single block inside the chosen family, except
    occurrences which are the sole charge of their gate in that family. -/
def returned (F : List Gate) (B : Nat → Bool) (r : Nat) :=
  forced F B - forced F (side B (fun i => i != r))

theorem contribution (p : Valid F) (h : Dense F d k B)
    (m : r ∈ affected F) (a : B r) :
    d r + k + (if 1 < countBad F B then 1 else 0) +
      (forced F B - regional B (toll F d k)) ≤ returned F B r := by
  let C := fun i => i != r
  have z : r ∈ blocks := (List.mem_filter.mp m).1
  have one (A : List Nat) (n : A.Nodup) (q : r ∈ A) :
      A.filter (side B (complement C)) = [r] := by
    have f : A.filter (side B (complement C)) ⊆ [r] := by
      intro j u
      have t := (List.mem_filter.mp u).2
      simp [side,complement,C] at t
      simp [t.2]
    have y : r ∈ A.filter (side B (complement C)) := List.mem_filter.mpr
      ⟨q,by simp [side,complement,C,a]⟩
    have v := subLen (n.filter (side B (complement C))) f
    have e := List.length_pos_of_mem y
    obtain ⟨j,o⟩ := List.length_eq_one_iff.mp (show (A.filter (side B (complement C))).length = 1 by
      rw [List.length_cons,List.length_nil] at v;omega)
    rw [o] at y ⊢;rw [List.mem_singleton.mp y]
  have u := splitList blocks B C (toll F d k)
  rw [one _ (by decide) z,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil] at u
  have y := (splitList (affected F) B C (fun _ => 0)).2
  rw [one (affected F) ((show blocks.Nodup by decide).filter _) m,List.length_cons,List.length_nil] at y
  have v := properSum p h (C:=side B C) (by unfold sizeOfSet;omega)
  have e := h.enough
  have r1 : toll F d k r = d r + k := by simp [toll,m]
  change _ ≤ forced F B - forced F (side B C)
  unfold regional at v e ⊢
  unfold countBad at v ⊢
  split at v <;> split <;> omega

theorem lightRule (p : Least F) (l : F.length ≤ 87) :
    ∃ (d : Rate) (P : Bundle.Plan), (∀ r, ExactSaving F r (d r)) ∧
    P.root = F ∧ Bundle.Valid P ∧ routedCost F = Bundle.totalCost P + (blocks.map d).sum ∧
    (∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size P)) ∧
    (∀ C, F.length + forced F C ≤ Bundle.totalCost P + regional C d ∧
      (coupled F (complement C) → F.length + forced F C < Bundle.totalCost P + regional C d)) ∧
    ∀ k, F.length + k * (affected F).length ≤ Bundle.totalCost P → ∃ B, Dense F d k B := by
  obtain ⟨d,Q,e,v,t,n,_,u⟩ := regionMinimum p.valid
  exact ⟨d,Q,e,v,t,n,u,fun C => ⟨upperForced ⟨p.valid.ok,p.shortest⟩ C u t v,
      sharpForced p C u t v⟩,locate p l n⟩

#print axioms lightRule
#print axioms twoShared
#print axioms contribution
end
end MC.Cut.Strip.Fold.Triad.Core
