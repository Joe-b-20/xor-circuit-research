import RelayOutside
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
open Classical
/-- A budget for all regions except r. -/
def restSum (r : Nat) (d : Rate) := ((blocks.filter fun i => i != r).map d).sum

theorem restTotal (s : r ∈ blocks) (f : Rate) :
    restSum r (fun i => amountIn i f) + amountIn r f = (positions.map f).sum := by
  rw [←Trail.account]
  simp [blocks] at s
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [restSum,blocks] <;> omega

def outsideCost (F : List Gate) (r : Nat) :=
  kept F - bonus F r + restSum r (fun j => amountIn j (Routes.size F)) + reserveAt F r

theorem outsideBound (p : Valid F) (s : r ∈ blocks) (d : Rate)
    (h : ∀ i, CanSave F i (d i)) : 80 + restSum r d ≤ outsideCost F r := by
  let P := fun i => Classical.choose (h i)
  have q (i) : (P i).root = F ∧ Bundle.Valid (P i) ∧
      d i + amountIn i (Bundle.size (P i)) ≤ amountIn i (Routes.size F) :=
    Classical.choose_spec (h i)
  let f := Bundle.size (Trail.bind F P)
  have u (i) : amountIn i f = amountIn i (Bundle.size (P i)) := by
    unfold amountIn
    congr 1;apply List.map_congr_left
    intro j _
    by_cases z : block j = i
    · simp [z,f,Bundle.size,Trail.bind]
    rw [if_neg z,if_neg z]
  have b (L : List Nat) :
      (L.map d).sum + (L.map fun i => amountIn i f).sum ≤
      (L.map fun i => amountIn i (Routes.size F)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,u]
      have := (q i).2.2;omega
  have a := outsidePlan p (bindOK p (P:=P) (fun i => ⟨(q i).1,(q i).2.1⟩)) rfl s
  change 80 + amountIn r f + bonus F r ≤ kept F + (positions.map f).sum + reserveAt F r at a
  have v : restSum r d + restSum r (fun i => amountIn i f) ≤
      restSum r (fun i => amountIn i (Routes.size F)) := b _
  rw [←restTotal s] at a;unfold outsideCost;omega

theorem onlyPaid (p : Valid F) (f : affected F = [r]) : outsideCost F r ≤ F.length := by
  have s := (firstArrival p f).1
  have t := restTotal s (Routes.size F)
  have c : F.length + repeats F = kept F + (positions.map (Routes.size F)).sum + Routes.absent F :=
    Routes.balance F
  by_cases a : r = 0 ∨ r = 3
  · have l := paidReserve p a f
    change kept F + (positions.map (Routes.size F)).sum + budgetPair F r ≤ _ at l
    have y : Joint.paid F r ≤ kept F := by
      apply subLen ((gatesND p.fr).filter _)
      intro g m
      obtain ⟨u,v⟩ := List.mem_filter.mp m
      exact List.mem_filter.mpr ⟨u,(Bool.and_eq_true_iff.mp v).1⟩
    rw [pairAmount a] at t
    rw [outsideCost,bonus,reserveAt,if_pos a,if_pos a];omega
  have m : r ∈ Ripple.singles := by simp [blocks] at s;simp [Ripple.singles];omega
  rw [Ripple.soloAmount m] at t
  have l : repeats F + (F.filter (Ripple.marked r)).length ≤ Routes.size F r := by
    have h (G : List Gate) (y : G ⊆ F) :
        (G.map (extraAt F)).sum + (G.filter (Ripple.marked r)).length ≤ (G.filter (privateAt F r)).length := by
      induction G with
      | nil => simp
      | cons g G ih =>
        obtain ⟨n,v⟩ := List.cons_subset.mp y
        have u := Ripple.soloUnit p (Ripple.onePosition m) f n
        have := ih v
        rw [List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
        cases h : Ripple.marked r g <;> cases l : privateAt F r g <;> simp [h,l] at u ⊢ <;> omega
    exact h F (List.Subset.refl _)
  rw [outsideCost,bonus,reserveAt,if_neg a,if_neg a];omega

theorem alone80 (p : Valid F) (f : affected F = [r]) : 80 ≤ F.length := by
  have := outsideBound p (firstArrival p f).1 _ (Ripple.localToll p)
  have := onlyPaid p f;omega

theorem minimumTwo (p : Valid F) (l : F.length ≤ 79) : 2 ≤ (affected F).length := by
  have d := below80 p l
  have u := Lens.anyBad p (by omega)
  match e : affected F with
  | [] => simp [e] at u
  | [r] => have := alone80 p e;omega
  | _::_::_ => simp

end
end MC.Cut.Strip.Fold
