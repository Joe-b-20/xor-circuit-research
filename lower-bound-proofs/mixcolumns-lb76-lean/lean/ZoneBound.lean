import ZoneFirst
import ZoneCombined
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}

theorem pairThree (p : Local F) : 1 ≤ margin F 3 + delta F 3 + delta F 4 := by
  by_cases z : delta F 4 = 0
  · have a := elevenThird p z
    have b := triple p
    have d := together p
    have y := (margins p.fr).2.2
    rw [delta,show billAt 3 = 17 by decide]
    omega
  omega

/-- Both disjoint surcharges hold using only the forward masks.
No condition on the reverse responses is needed. -/
theorem local85 (p : Local F) : 85 ≤ F.length := by
  have sums (s : List Nat) (v : s ⊆ positions) :
      (s.map billAt).sum + (s.map (delta F)).sum = (s.map (feeAt (stage F))).sum +
        (s.map (size F)).sum + 4*s.length := by
    induction s with
    | nil => simp
    | cons j s ih =>
      obtain ⟨a,c⟩ := List.cons_subset.mp v
      have l := atLeast p a
      have k := ih c
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [delta];omega
  have w := sums positions (List.Subset.refl _)
  rw [show (positions.map billAt).sum = 115 by native_decide,show positions.length = 8 by decide] at w
  have a := pairZero p
  have b := pairThree p
  have l : delta F 0 + delta F 1 + delta F 3 + delta F 4 ≤ (positions.map (delta F)).sum := by
    rw [show positions = [0,1,2,3,4,5,6,7] by decide]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
  have y := (margins p.fr).1
  have d := distinctCost p
  have k : (positions.map (feeAt (stage F))).sum ≤ kept F :=
    Nat.le_trans (feesAt _) (stageInfo p.fr).2.2.2.2
  change margin F 0 + margin F 3 ≤ kept F - (positions.map (feeAt (stage F))).sum at y
  omega

theorem closed85 (h : Computes G) (c : ClosedAt G) : 85 ≤ G.length := by
  obtain ⟨F,s,w,r,v⟩ := reduce h.1
  exact Nat.le_trans (local85 (F:=F) ⟨⟨w,fun x m => v (h.2 _ m)⟩,r,fun g m => c _ (s.subset m)⟩)
    s.length_le

#print axioms MC.Cut.Strip.Zones.closed85
end MC.Cut.Strip.Zones
