import StrongPlan
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.Innovations (sums)
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}

def lift (x : Code) : Mask := x.zeroExtend 32
def maskSpan (L : List Code) := sums (L.map lift)
def rankRows (L : List Code) := goal.filter fun t => (maskSpan L).contains (lift t)

private theorem subSums {A B : Word} (h : A.Sublist B) : (sums A).Sublist (sums B) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | @cons a b l h ih =>
    rw [sums];exact ih.trans (List.sublist_append_left _ _)
  | cons₂ l h ih => rw [sums,sums]; exact ih.append (ih.map _)

theorem liftMem {x : Code} {L : List Code} (m : x ∈ L ∨ x = 0) : lift x ∈ maskSpan L := by
  rcases m with m|rfl
  · induction L with
    | nil => contradiction
    | cons y L ih =>
      rw [maskSpan,List.map_cons,sums]
      rcases List.mem_cons.mp m with rfl|v
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨0,MC.Innovations.zero _,by simp⟩)
      exact List.mem_append_left _ (ih v)
  exact MC.Innovations.zero _

theorem rankMem {x y : Code} {L : List Code} (a : x ∈ L ∨ x = 0) (b : y ∈ L ∨ y = 0)
    (t : x ^^^ y ∈ goal) : x ^^^ y ∈ rankRows L := by
  apply List.mem_filter.mpr;refine ⟨t,List.contains_iff_mem.mpr ?_⟩
  rw [show lift (x ^^^ y) = lift x ^^^ lift y by unfold lift;bv_decide]
  exact MC.Innovations.add (liftMem a) (liftMem b)

theorem rankBound (L : List Code) : (rankRows L).length ≤ L.length := by
  have nd : (sums (goal.map lift)).Nodup := by native_decide
  have h : (rankRows L).Sublist goal := List.filter_sublist
  have d := nd.sublist (subSums (h.map lift))
  have sub : sums ((rankRows L).map lift) ⊆ sums (L.map lift) := by
    apply MC.Innovations.included
    intro x m
    obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mp (List.mem_filter.mp k).2
  have e := subLen d sub
  rw [MC.Innovations.sumsize,MC.Innovations.sumsize,List.length_map,List.length_map] at e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
