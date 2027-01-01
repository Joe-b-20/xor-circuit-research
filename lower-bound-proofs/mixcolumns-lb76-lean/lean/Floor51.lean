import PriceThirtyFour

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoHoles Core.Trim
open Seventh (incoming)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate}


theorem overPrice48 (ok : Computes F) :
    over F + 48 + cost (captured F localRows).length ≤ visible F ∧
    over F + 48 + shortCost (captured F shortRows).length +
      (if (boundary F).contains 4 then 1 else 0) ≤ visible F := by
  obtain ⟨a,b⟩ := table ok
  have := visiblePartition F
  have := overCost34 ok
  exact ⟨by omega,by omega⟩

theorem subtotal51 (ok : Computes F) : 51 ≤ visible F + (F.filter aux2).length :=
  (jointPrices34 ok).2.2

/-- At the new lower endpoint for visible gates plus stripe-2 auxiliaries,
    the three profiles below are the only possibilities. -/
structure Floor51 (F : List Gate) : Prop where
  exactTotal : visible F + (F.filter aux2).length = 51
  charge : (F.filter charged).length = over F + 34
  spending : over F + (F.filter incoming).length + (F.filter aux2).length = 17
  repeats : effective F = over F
  classes :
    (over F = 1 ∧ (F.filter incoming).length = 15 ∧ (F.filter aux2).length = 1) ∨
    (over F = 1 ∧ (F.filter incoming).length = 16 ∧ (F.filter aux2).length = 0 ∧
      13 ≤ (F.filter allExt).length) ∨
    (over F = 2 ∧ (F.filter incoming).length = 15 ∧ (F.filter aux2).length = 0)

private theorem fresh51 (p : Valid F) (low : visible F + (F.filter aux2).length ≤ 51) :
    Floor51 F := by
  have := overCost34 p.ok
  have := visiblePartition F
  have := subtotal51 p.ok
  have := (crossing p.ok (by omega)).2
  have := (compareRepeats F).1
  have ex := twoExits p (smallAux p (by omega))
  obtain ⟨_,m⟩ := List.exists_mem_of_length_pos (show 0 < (exits2 F).length by omega)
  have := fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  have := twelve124 p (by omega)
  have := allExtCount F
  have no : ¬ (((F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12) ∧
      (F.filter aux2).length = 0 ∧ effective F = 1) := by
    rintro ⟨a,b,c⟩
    obtain ⟨G,v,_,j⟩ := (wideSavings p a b c).2
    have := overCost34 v.ok
    omega
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- Trimming cannot reduce any term in an already minimal subtotal.
    The conclusions therefore apply to the submitted program itself. -/
theorem floor51 (ok : Computes F) (low : visible F + (F.filter aux2).length ≤ 51) :
    Floor51 F := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,w,r,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have v : Valid G := ⟨w,r⟩
  have := (s.filter aux2).length_le
  have := (s.filter incoming).length_le
  have := (s.filter charged).length_le
  have := visiblePartition F
  have := visiblePartition G
  have := (s.filter allExt).length_le
  have := subtotal51 v.ok
  obtain ⟨n,k,d,u,t⟩ := fresh51 v (by omega)
  have ch : G.filter charged = F.filter charged := (s.filter charged).eq_of_length_le (by omega)
  have b : base G = base F := by
    unfold base
    unfold charged at ch
    rw [ch]
  have eo : over G = over F := by unfold over; rw [b]
  have ee : effective G = effective F := by unfold effective; rw [b]
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem repeatFree52 (ok : Computes F) (free : over F = 0) :
    52 ≤ visible F + (F.filter aux2).length := by
  apply Nat.le_of_not_gt
  intro l
  have := (floor51 ok (by omega)).classes
  omega

/-- In the two-repeat case the missing positions lie in a common plane. -/
theorem doubleAt51 (p : Valid F) (low : visible F + (F.filter aux2).length ≤ 51)
    (eq : over F = 2) : doublePosition F := by
  have r := floor51 p.ok low
  have a := r.classes
  have b := r.repeats
  have z : (F.filter aux2).length = 0 := by omega
  have sp : quietAux F := fun _ m => by have := List.length_pos_of_mem m;omega
  exact twoOddPlane p (quietExitsAux p sp (by omega)) (by omega) z (by omega)

end
end MC.Cut.Strip.Fold.Triad.Exterior

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior TwoHoles
set_option maxHeartbeats 5000000
variable {F : List Gate}

/-- The new projected floor charges a further gate when the second
    route and either the fifth or the sixth are clean. -/
theorem cleanPair79 (p : Valid F) (c : Clean F [2,5] ∨ Clean F [2,6]) :
    79 + over F + (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ F.length := by
  have := (overPrice48 p.ok).2
  rcases c with c|c
  · have := QuietRoutes.cost true p c
    have := seven true p
    omega
  have := QuietRoutes.cost false p c
  have := seven false p
  omega

theorem noBranch79 (p : Valid F) (c : Clean F [5,6])
    (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    79 + over F + Exterior.shortCost (Exterior.captured F Exterior.shortRows).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  have a := (overPrice48 p.ok).2
  obtain ⟨b,d⟩ := noBranchPrice p m z
  have h := visibleAux56 p c
  change Exterior.visible F + 26 + (F.filter aux2).length + _ ≤ F.length at h
  split at a
  · omega
  next v =>
    have := d (fun t => v (List.contains_iff_mem.mpr t))
    omega

/-- At most 78 gates in a fresh implementation force a branch at
    stripe 2 whenever the fifth and sixth routes are both clean. -/
theorem forcedAt78 (p : Valid F) (l : F.length ≤ 78) (c : Clean F [5,6]) :
    2 ∈ branchBlocks F := by
  have m : 2 ∈ affected F := by
    apply Classical.byContradiction;intro n
    have u : 5 ∉ affected F := fun t => c 5 (by decide) (of_decide_eq_true (List.mem_filter.mp t).2)
    have h : Clean F [2,5] := cleanOf F (by decide) (List.Subset.refl _) (by
      intro j a;simp at a;rcases a with rfl|rfl
      · exact n
      exact u)
    have := cleanPair79 p (.inl h)
    omega
  apply Classical.byContradiction;intro z
  have := noBranch79 p c m z
  omega


/-- Size 77 and two clean routes force a tight subtotal, no payment
    on stripe 4 and a branch on stripe 2. -/
theorem clean56At77 (p : Valid F) (l : F.length ≤ 77) (c : Clean F [5,6]) :
    F.length = 77 ∧ Floor51 F ∧ Joint.paid F 4 = 0 ∧ 2 ∈ branchBlocks F ∧
    (over F = 2 → doublePosition F) := by
  have h := visibleAux56 p c
  change Exterior.visible F + 26 + (F.filter aux2).length + _ ≤ F.length at h
  have := subtotal51 p.ok
  refine ⟨by omega, floor51 p.ok (by omega), ?_, forcedAt78 p (by omega) c,
    doubleAt51 p (by omega)⟩
  split at h <;> omega

theorem clean56NoRepeat (p : Valid F) (c : Clean F [5,6]) (k : over F = 0) :
    78 + (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  have h := visibleAux56 p c
  change Exterior.visible F + 26 + (F.filter aux2).length + _ ≤ F.length at h
  have := repeatFree52 p.ok k
  omega

end MC.Cut.Strip.Fold.Triad.QuietRoutes
