import LocalLedger
import QuietDouble
import RouteGrowth

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
open TwoHoles (in12 aux2 exits2)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x : Mask}

private def path2 (F : List Gate) (g : Gate) := usedAt F 2 (val g)

private theorem pathkeep (m : x ∈ wires G) (v : usedAt F 2 x) :
    x ∈ wires (G.filter (path2 F)) := by
  rcases List.mem_append.mp m with s|s
  · obtain ⟨g,k,rfl⟩ := List.mem_map.mp s
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,v⟩))
  exact List.mem_append_right _ s

private theorem pathwf (p : Valid F) (sub : G ⊆ F) (w : wellFormed G) :
    wellFormed (G.filter (path2 F)) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨⟨a,b⟩,k⟩ := wf_cons.mp w
    rw [List.filter_cons]
    split
    next v =>
      obtain ⟨l,r⟩ := p.closed g m 2 (by decide) v
      exact wf_cons.mpr ⟨⟨pathkeep a l,pathkeep b r⟩,ih s k⟩
    exact ih s k

/-- No quiet signal with a low component in this cone uses a high coordinate. -/
def localQuiet (F : List Gate) : Prop :=
  ∀ x ∈ wires F, usedAt F 2 x → Triple.quiet x → x &&& in12 ≠ 0 → seeAt 2 x = x

private theorem allExits (p : Valid F) (only : localQuiet F)
    (off : ∀ g ∈ F, val g ∈ primary (col 2) → seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2) :
    2 ≤ (exits2 (F.filter (path2 F))).length := by
  have s : primary (col 2) ⊆ (exits2 (F.filter (path2 F))).map val := by
    intro x m
    obtain ⟨g,u,rfl⟩ := TwoHoles.hasGate p m
    have a : usedAt F 2 (val g) := Routes.selected m
    obtain ⟨l,r⟩ := p.closed g u 2 (by decide) a
    obtain ⟨v,w⟩ := Flow.parents p u
    have n : ¬Triple.quiet g.1 := by
      intro t
      have t' : Triple.quiet g.2 := by rw [←TwoHoles.quietSame2 m];exact t
      have j := (Exterior.rowHot (g:=g) (List.contains_iff_mem.mpr m)).2
      obtain ⟨h,k⟩ := off g u m
      by_cases y : g.1 &&& in12 ≠ 0
      · exact h (only _ v l t y)
      exact k (only _ w r t' (by unfold val at j;bv_decide))
    exact List.mem_map_of_mem (TwoHoles.exitOf (List.mem_filter.mpr ⟨u,a⟩) m n)
  have := subLen (show (primary (col 2)).Nodup by native_decide) s
  rw [List.length_map,show (primary (col 2)).length = 4 by decide] at this
  omega

private theorem seenLow (p : Valid F) (only : localQuiet F) (m : g ∈ F)
    (use : path2 F g) (k : lowStep g) : Exterior.edge g &&& (stripe 4 ||| stripe 5 ||| stripe 6) = 0 := by
  obtain ⟨i,n⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨l,r⟩ := p.closed g m 2 (by decide) use
  obtain ⟨a,b⟩ := Flow.parents p m
  have agree : seeAt 2 (Exterior.edge g) = Exterior.edge g := by
    apply only _ _ _ _ (bne_iff_ne.mp n)
    · unfold Exterior.edge; split <;> assumption
    · unfold Exterior.edge; split <;> assumption
    have := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp i).2
    unfold Exterior.edge;split <;> grind
  rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at agree
  unfold stripe at agree ⊢
  bv_decide

private theorem disjointCount (p : Valid F) (only : localQuiet F) (sub : G ⊆ F) :
    ((G.filter (path2 F)).filter lowStep).length +
    (G.filter fun g => Seventh.incoming g && (Exterior.edge g &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0)).length ≤
      (G.filter Seventh.incoming).length := by
  rw [List.filter_filter]
  induction G with
  | nil => simp
  | cons g G ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    have := ih s
    have d : (path2 F g && lowStep g) →
        Seventh.incoming g ∧ (Exterior.edge g &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0) = false := by
      intro v
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
      exact ⟨(Bool.and_eq_true_iff.mp b).1,by simp [seenLow p only m a b]⟩
    simp only [List.filter_cons]
    grind only [List.length_cons]

/-- In a cone with only local quiet helpers, the nine transfers needed by
    output 2 are disjoint from every transfer carrying stripes 4, 5 or 6. -/
theorem nineLocal (p : Valid F) (z : over F = 0) (j : (F.filter pure2).length ≤ 2)
    (only : localQuiet F)
    (off : ∀ g ∈ F, val g ∈ primary (col 2) → seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2) :
    9 + (F.filter fun g => Seventh.incoming g && (Exterior.edge g &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0)).length ≤
      (F.filter Seventh.incoming).length := by
  let G := F.filter (path2 F)
  have sub : G.Sublist F := List.filter_sublist
  have wf : wellFormed G := pathwf p (List.Subset.refl _) p.ok.1
  have fr : Fresh G := Zones.freshWires (List.Nodup.sublist
    (List.Sublist.append (sub.map val) (List.Sublist.refl inputs)) (wiresND p.fr))
  have out : primary (col 2) ⊆ wires G := fun {_} m =>
    pathkeep (p.ok.2 _ (RankEdit.over 2 (by decide) m)) (Routes.selected m)
  have aux : G.filter aux2 ⊆ F.filter pure2 := by
    intro g m
    obtain ⟨u,t⟩ := List.mem_filter.mp m
    obtain ⟨a,b⟩ := List.mem_filter.mp u
    obtain ⟨q,n⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1
    have e := only (val g) (List.mem_append_left _ (List.mem_map_of_mem a)) b q (bne_iff_ne.mp n)
    exact List.mem_filter.mpr ⟨a,Bool.and_eq_true_iff.mpr ⟨t,beq_iff_eq.mpr e⟩⟩
  have budget := subLen ((gatesND fr).filter _) aux
  have u := (compareRepeats F).1
  have z' := stableSub sub (stableZero (by omega))
  have := elevenLocal z' wf fr out (allExits p only off)
  have := disjointCount p only (List.Subset.refl _)
  unfold G at *
  omega
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
