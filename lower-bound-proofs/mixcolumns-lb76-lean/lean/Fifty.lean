import ChargeRise

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoHoles Core.Trim
open Seventh (incoming)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate}

/-- Only three numerical configurations can attain the visible and
    auxiliary floor. The counts refer to the original submitted list. -/
structure FloorFifty (F : List Gate) : Prop where
  exactTotal : visible F + (F.filter aux2).length = 50
  charge : (F.filter charged).length = over F + 33
  spending : over F + (F.filter incoming).length + (F.filter aux2).length = 17
  repeats : effective F = over F
  classes :
    (over F = 1 ∧ (F.filter incoming).length = 15 ∧ (F.filter aux2).length = 1) ∨
    (over F = 1 ∧ (F.filter incoming).length = 16 ∧ (F.filter aux2).length = 0) ∨
    (over F = 2 ∧ (F.filter incoming).length = 15 ∧ (F.filter aux2).length = 0)
  outside : ¬Zones.feeds (MC.Cut.book 7 (stage F))
  odd : ¬evenActive F
  helpers : 12 ≤ (F.filter Triple.helper).length
  live : 28 ≤ (F.filter Triple.live).length

private theorem fresh50 (p : Valid F) (low : visible F + (F.filter aux2).length ≤ 50) :
    (F.filter charged).length = over F + 33 ∧ effective F = over F ∧
    1 ≤ over F ∧ 15 ≤ (F.filter incoming).length := by
  have := overCost33 p.ok
  have := visiblePartition F
  have := joint50 p.ok
  have := (crossing p.ok (by omega)).2
  have := (compareRepeats F).1
  obtain ⟨_,m⟩ := List.exists_mem_of_length_pos
    (show 0 < (exits2 F).length from Nat.lt_of_lt_of_le (by decide) (twoExits p (smallAux p (by omega))))
  have := fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  have no : ¬ ((F.filter incoming).length = 15 ∧
      (F.filter aux2).length = 0 ∧ effective F = 1) := by
    rintro ⟨a,b,c⟩
    obtain ⟨G,v,_,j⟩ := (wideSavings p (.inl a) b c).2
    have := overCost33 v.ok
    omega
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem floorFifty (ok : Computes F) (low : visible F + (F.filter aux2).length ≤ 50) :
    FloorFifty F := by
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
  have := joint50 v.ok
  obtain ⟨k,d,u,t⟩ := fresh50 v (by omega)
  have ch : G.filter charged = F.filter charged := (s.filter charged).eq_of_length_le (by omega)
  have b : base G = base F := by
    unfold base
    unfold charged at ch
    rw [ch]
  have eo : over G = over F := by unfold over; rw [b]
  have ee : effective G = effective F := by unfold effective; rw [b]
  obtain ⟨odd,h,l⟩ := smallSubtotal ok low
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,odd,h,l⟩
  intro f
  have := feedAny ok f
  omega

theorem quiet56At76 (ok : Computes F) (l : F.length ≤ 76) (c : Clean F [5,6]) :
    FloorFifty F ∧ Joint.paid F 4 = 0 ∧ 2 ∈ branchBlocks F ∧ 7 ∈ affected F ∧
      (over F = 2 → doublePosition F) := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have h := visibleAux56 p c
  change visible F + 26 + (F.filter aux2).length + _ ≤ F.length at h
  have := joint50 ok
  have r := floorFifty ok (by omega)
  refine ⟨r,by split at h <;> omega,forcedBranch ok l c,?_,?_⟩
  · apply Classical.byContradiction;intro u
    have cl : Clean F [7] := cleanOf F (by decide) (List.Subset.refl _) (by simpa using u)
    have := cleanSeven34 p cl
    have := r.charge
    omega
  intro eq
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
theorem cleanPair78 (p : Valid F) (c : Clean F [2,5] ∨ Clean F [2,6]) :
    78 + over F + (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ F.length := by
  have := (overPrice47 p.ok).2
  rcases c with c|c
  · have := QuietRoutes.cost true p c
    have := seven true p
    omega
  have := QuietRoutes.cost false p c
  have := seven false p
  omega

theorem noBranch78 (p : Valid F) (c : Clean F [5,6])
    (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    78 + over F + Exterior.shortCost (Exterior.captured F Exterior.shortRows).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  have a := (overPrice47 p.ok).2
  obtain ⟨b,d⟩ := noBranchPrice p m z
  have h := visibleAux56 p c
  change Exterior.visible F + 26 + (F.filter aux2).length + _ ≤ F.length at h
  split at a
  · omega
  next v =>
    have := d (fun t => v (List.contains_iff_mem.mpr t))
    omega

/-- At most 77 gates in a fresh implementation force a branch at
    stripe 2 whenever the fifth and sixth routes are both clean. -/
theorem forcedAt77 (p : Valid F) (l : F.length ≤ 77) (c : Clean F [5,6]) :
    2 ∈ branchBlocks F := by
  have m : 2 ∈ affected F := by
    apply Classical.byContradiction;intro n
    have u : 5 ∉ affected F := fun t => c 5 (by decide) (of_decide_eq_true (List.mem_filter.mp t).2)
    have h : Clean F [2,5] := cleanOf F (by decide) (List.Subset.refl _) (by
      intro j a;simp at a;rcases a with rfl|rfl
      · exact n
      exact u)
    have := cleanPair78 p (.inl h)
    omega
  apply Classical.byContradiction;intro z
  have := noBranch78 p c m z
  omega

end MC.Cut.Strip.Fold.Triad.QuietRoutes
