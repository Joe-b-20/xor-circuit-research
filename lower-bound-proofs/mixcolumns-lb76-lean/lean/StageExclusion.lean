import Route98

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {P : Bundle.Plan}

/-- The mask count of a fresh stage includes its original inputs. -/
theorem stageCard (fr : Fresh F) : (stage F).length = Joint.kept F + inputs.length := by
  induction F with
  | nil => rfl
  | cons g F ih =>
    have n : val g ∉ stage F := fun m => fr.1 ((stageInfo fr.2).2.1 m)
    have prior := ih fr.2
    unfold Joint.kept at prior ⊢
    rw [stage]
    split
    · have z : F.filter (fun j => (val g::stage F).contains (val j)) =
          F.filter (fun j => (stage F).contains (val j)) := by
        apply List.filter_congr;intro j m
        have o : val j ≠ val g := fun eq => fr.1 (eq ▸ tailVal (List.mem_map_of_mem m))
        simp [o]
      rw [List.length_cons,List.filter_cons,if_pos (List.contains_iff_mem.mpr List.mem_cons_self),
        List.length_cons,z,prior]
      omega
    rw [List.filter_cons,if_neg (fun h => n (List.contains_iff_mem.mp h))]
    exact prior

/-- A plan can be reused unchanged when all of its original stage
    values are present. The only price change is the size of the stage. -/
theorem stageTransfer (ok : Computes F) (l : F.length ≤ 76) (v : Bundle.Valid P)
    (sub : stage P.root ⊆ stage F) :
    89 + (stage P.root).length ≤ Bundle.totalCost P + (stage F).length := by
  have p : Routes.Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  let Q : Bundle.Plan := ⟨F,P.run⟩
  have inc (i : Nat) : (P.run i).map val ⊆ (Q.run i).map val := List.Subset.refl _
  have q : Bundle.Valid Q := ⟨ok.1,p.fr,fun i m =>
    Bundle.monoRun (v.ready i m) (Harbor.extSupply sub inc i),fun i m =>
    List.Subset.trans (v.out i m) ((Harbor.bigger sub inc).store i)⟩
  have z := QuietRoutes.plans89 ok l Q rfl q
  change 89 ≤ Joint.kept F + (positions.map (Bundle.size P)).sum at z
  unfold Bundle.totalCost
  rw [stageCard v.fr,stageCard p.fr]
  omega

theorem excludedStage (ok : Computes F) (v : Bundle.Valid P) (c : Bundle.totalCost P ≤ 88)
    (same : (stage P.root).Perm (stage F)) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  have := stageTransfer ok (by omega) v same.subset
  have := same.length_eq
  omega

theorem lensIdentity (F : List Gate) : Bundle.totalCost (Lens.plan F) = Lens.cost F := by
  have t : Bundle.size (Lens.plan F) = Lens.amount F := by
    funext i;unfold Bundle.size Lens.plan Lens.sliced Lens.amount;simp
  rw [Bundle.totalCost,t]
  rfl

theorem witnessPlan : Bundle.Valid (Lens.plan MC.witness) ∧
    Bundle.totalCost (Lens.plan MC.witness) = 88 := by
  have p := Lens.validPlan Routes.validWitness
  have := Lens.shorter MC.witness
  have := Routes.countWitness.1
  have b := Bundle.cost88 p
  rw [lensIdentity] at b ⊢
  exact ⟨p,by omega⟩

/-- This condition depends only on the set of staged masks, not on the
    order of their production or any of the non-stage intermediates. -/
theorem differentStage (ok : Computes F) (l : F.length ≤ 76) :
    ¬ (stage MC.witness).Perm (stage F) := by
  intro h
  have := excludedStage ok witnessPlan.1 (Nat.le_of_eq witnessPlan.2) h
  omega

theorem projected89 (ok : Computes F) (l : F.length ≤ 76) :
    89 ≤ Lens.cost F ∧ 13 + Lens.blanks F ≤ Lens.copies F := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have b := QuietRoutes.plans89 ok l _ rfl (Lens.validPlan p)
  rw [lensIdentity] at b
  have := Lens.balance F
  exact ⟨b,by omega⟩

theorem projectedNet12 (ok : Computes F) (h : Lens.copies F ≤ 12 + Lens.blanks F) :
    77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  have := (projected89 ok (by omega)).2
  omega

#print axioms differentStage
end
end MC.Cut.Strip.Fold.Triad.Core
