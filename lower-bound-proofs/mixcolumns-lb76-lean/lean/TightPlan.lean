import ForceBoundary
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Exterior ShortCover
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
noncomputable section
variable {F G : List Gate}

private theorem auxSplit (p : Valid F) (G : List Gate) (h : G ⊆ F) :
    (G.filter TwoHoles.aux2).length ≤ (G.filter pure2).length + (G.filter (mixed F)).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    obtain ⟨j,s⟩ := List.cons_subset.mp h
    have a := ih s
    have b : TwoHoles.aux2 g → pure2 g ∨ mixed F g := by
      intro t
      by_cases u : seeAt 2 (val g) = val g
      · exact .inl (Bool.and_eq_true_iff.mpr ⟨t,beq_iff_eq.mpr u⟩)
      obtain ⟨q,v⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1
      have w : seeAt 2 (val g) ≠ 0 := by
        rw [seeAt,show Lens.window 2 = TwoHoles.in12 by decide];exact bne_iff_ne.mp v
      obtain ⟨k,m,e⟩ := LowFacts.mixedWire p
        (List.mem_append_left _ (List.mem_map_of_mem j)) q u w
      have r := (List.mem_filter.mp m).2
      right;unfold mixed outside at r ⊢;rwa [e] at r
    simp only [List.filter_cons]
    grind only [List.length_cons]

theorem noisyBudget (p : Valid F) (s : Plan88 F) (b : 4 ∈ Exterior.boundary F) :
    18 ≤ over F + (F.filter Seventh.incoming).length + (F.filter pure2).length +
      (noisyCodes F).length := by
  have e : (noisyCodes F).length = (F.filter (mixed F)).length := List.length_map _
  have := (compareRepeats F).1
  by_cases v : over F = 0
  · have := (effectiveOrFifteen p (by omega)).2
    have := auxSplit p F (List.Subset.refl _)
    omega
  have := twoPure p s
  have := fifteen p.ok b
  omega

theorem spanPressure (p : Valid F) :
    8 ≤ (Exterior.captured F shortRows).length + (direct F).length + (noisyCodes F).length +
      2 * (plainCodes F).length := by
  by_cases h : (plainCodes F).length ≤ 3
  · have a := rankShort p
    have b := rankBound (noisyCodes F)
    have c := strongBound (plainCodes F) h
    have e : direct F = directRows F := rfl
    rw [e];omega
  omega

structure TightPlan (F : List Gate) : Prop where
  len : F.length = 76
  branch : 2 ∈ branchBlocks F
  boundary4 : 4 ∈ Exterior.boundary F
  feed : Zones.feeds (MC.Cut.book 7 (stage F))
  charge : (F.filter charged).length = 34 + over F
  exactBill : 12 + Exterior.visible F + (F.filter pure2).length + Joint.paid F 4 +
      Joint.paid F 5 + Joint.paid F 6 + (F.filter (outside F)).length = F.length
  incoming : 15 ≤ (F.filter Seventh.incoming).length ∧ (F.filter Seventh.incoming).length ≤ 20
  capture : (F.filter Seventh.incoming).length ≥ 17 →
      (Exterior.captured F shortRows).length + 32 = 2 * (F.filter Seventh.incoming).length
  pure : 2 ≤ (F.filter pure2).length ∧ (F.filter pure2).length + over F ≤ 3
  mixed : (noisyCodes F).length ≤ 2
  plain : (plainCodes F).length ≤ 4
  stage : 8 + (direct F).length = Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6
  directCount : (direct F).length ≤ 1

theorem tightPlan (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) : TightPlan F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have b := forceBoundary ok l s
  obtain ⟨f,c,u,_⟩ := forceThree ok l s
  have q := fedDirectBound p s f
  have k := countNoise F
  have n := noisyBudget p s b
  have h := spanPressure p
  have a := twoPure p s
  have j := branchBill p
  have i := visiblePartition F
  have t := (Exterior.table p.ok).2
  rw [if_pos (List.contains_iff_mem.mpr b)] at t
  have cap : (Exterior.captured F shortRows).length ≤ 8 :=
    Nat.le_trans (List.length_filter_le _ _) (show shortRows.length ≤ 8 by decide)
  have x : (F.filter Seventh.incoming).length ≥ 15 ∧
      ((F.filter Seventh.incoming).length = 15 → (Exterior.captured F shortRows).length = 0) ∧
      ((F.filter Seventh.incoming).length = 16 → (Exterior.captured F shortRows).length ≤ 1) ∧
      ((F.filter Seventh.incoming).length ≥ 17 →
        (Exterior.captured F shortRows).length + 32 ≤ 2*(F.filter Seventh.incoming).length) := by
    unfold shortCost at t
    repeat' first | omega | split at t
  have z : (F.filter charged).length = 34 + over F := by omega
  exact ⟨by omega,planBranchTwo ok l s,b,f,z,by omega,by omega,by omega,⟨a,u⟩,
    by omega,by omega,by omega,by omega⟩

#print axioms tightPlan
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
