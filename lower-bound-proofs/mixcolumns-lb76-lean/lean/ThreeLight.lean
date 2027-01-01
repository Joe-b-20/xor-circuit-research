import OneShort
import CaptureRank

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior ShortCover
open MC.Innovations (sums)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x : Mask}

/-- A low cone separated from high quiet signals forces the same
    nine-entry count as a light block. -/
def LowBudget (F : List Gate) : Prop :=
  over F = 0 → (F.filter pure2).length ≤ 2 →
    9 + (F.filter UpperInputs.hit).length ≤ (F.filter Seventh.incoming).length

theorem localBudget (p : Valid F) (s : Plan88 F) (only : localQuiet F) :
    LowBudget F :=
  fun z j => nineLocal p z j only (fun _ m v => forcedOutside2 p s j m v)

theorem emptyBudget (p : Valid F) (s : Plan88 F) (n : (noisyCodes F).length = 0) :
    LowBudget F := by
  apply localBudget p s
  intro x m _ q v
  apply Classical.byContradiction
  intro d
  have u : seeAt 2 x ≠ 0 := by
    rw [seeAt,show Lens.window 2 = TwoHoles.in12 by decide]
    exact v
  obtain ⟨g,t,_⟩ := LowFacts.mixedWire p m q d u
  have := List.length_pos_of_mem t
  rw [noisyCodes,List.length_map] at n
  omega

theorem lightNine (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (light : Drop.Light F 2) (z : over F = 0) (j : (F.filter pure2).length ≤ 2) :
    9 + (F.filter UpperInputs.hit).length ≤ (F.filter Seventh.incoming).length := by
  have off : ∀ g ∈ F, val g ∈ primary (col 2) → seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2 :=
    fun _ m v => forcedOutside2 p s j m v
  have u : Bridge.DoubleEntry F 2 ∨ ∃ w Y, Bridge.Uniform F 2 w Y := by
    rcases light with t|t|t
    · exact .inl t
    · exact .inr t
    exact False.elim (noTriangle2 p t off)
  exact nineLocal p z j (onlyLocalQuiet p l s u off) off

theorem budgetProfiles (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (d : LowBudget F) :
    profile F ∈ [(0,16,2,0,4,0,0), (0,15,3,0,4,0,0), (1,15,2,0,4,0,0)] := by
  have c := UpperInputs.capturedCost p
  have a := planEleven p.ok l s
  simp only [profiles11,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
  rcases a with h|h|h|h|h|h|h|h|h|h|h
  all_goals first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h) | skip
  all_goals
    simp only [profile,Prod.mk.injEq] at h
    have := d h.1 (Nat.le_of_eq h.2.2.1)
    rw [h.2.2.2.2.2.1] at c
    simp [Exterior.shortCost] at c
    omega

private theorem highSilent (p : Valid F) (b : (F.filter UpperInputs.hit).length ≤ 7)
    (m : x ∈ wires F) (n : ¬Triple.quiet x) : sig (code x) = 0 := by
  let A := UpperInputs.sevenRows.map UpperInputs.part
  have d : (sums A).Nodup := by unfold A;native_decide
  have h : UpperInputs.part x ∈ sums A := by
    apply Classical.byContradiction
    intro a
    have nd : (sums (UpperInputs.part x :: A)).Nodup := by
      simp only [Innovations.sums]
      apply List.nodup_append.mpr
      refine ⟨d,List.pairwise_map.mpr (List.Pairwise.imp
        (fun k e => k ((BitVec.xor_right_inj (UpperInputs.part x)).mp e)) d),?_⟩
      intro u i v j e
      obtain ⟨y,h,rfl⟩ := List.mem_map.mp j
      apply a
      rw [show UpperInputs.part x = u ^^^ y by bv_decide]
      exact Innovations.add i h
    have bound := UpperInputs.rank (F:=F) (U:=x::UpperInputs.sevenRows) nd (by
      intro y v
      rcases List.mem_cons.mp v with rfl|v
      · exact UpperInputs.span p m n
      exact UpperInputs.required p v)
    rw [show (x::UpperInputs.sevenRows).length = 8 by rfl] at bound
    omega
  have t : (sums A).all (fun a => sig (code a) == 0) := by unfold A;native_decide
  have y := beq_iff_eq.mp (List.all_eq_true.mp t _ h)
  simp only [sig,code,nib,UpperInputs.part,stripe,Mask,ShortCover.Code] at y ⊢
  bv_decide

/-- With at most fifteen incoming gates the only boundary tags are
    0 and 4. At sixteen, all seven high entries are already needed for
    output groups 4 and 7, so a visible cancellation still has zero
    short signature. -/
theorem budgetSig (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (d : LowBudget F) :
    ∀ g ∈ F, Triple.quiet (val g) → (Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true) →
      ShortCover.sig (ShortCover.code (val g)) = 0 := by
  intro g u q v
  by_cases b : (F.filter Seventh.incoming).length ≤ 15
  · have t := Exterior.constrained p.ok (tightPlan p.ok l s).boundary4 b (Exterior.touch p.ok u v)
    simp only [sig,code,nib,Exterior.tag,stripe,Mask,ShortCover.Code] at t ⊢
    bv_decide
  have a := budgetProfiles p l s d
  simp only [profile,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a
  have e : (F.filter UpperInputs.hit).length ≤ 7 := by
    have := d (by omega) (by omega)
    omega
  have same : Triple.quiet g.1 = Triple.quiet g.2 := by
    apply Bool.eq_iff_iff.mpr
    simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
      bne_eq_false_iff_eq,beq_iff_eq] at q ⊢
    unfold val at q;bv_decide
  obtain ⟨a₁,a₂⟩ := Flow.parents p u
  have y := highSilent p e a₁ (by grind)
  have z := highSilent p e a₂ (by grind)
  simp only [sig,code,nib,val,Mask,ShortCover.Code] at y z ⊢
  bv_decide

theorem lightProfiles (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (light : Drop.Light F 2) :
    profile F ∈ [(0,16,2,0,4,0,0), (0,15,3,0,4,0,0), (1,15,2,0,4,0,0)] :=
  budgetProfiles p l s (lightNine p l s light)

theorem lightSig (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (light : Drop.Light F 2) :
    ∀ g ∈ F, Triple.quiet (val g) → (Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true) →
      ShortCover.sig (ShortCover.code (val g)) = 0 :=
  budgetSig p l s (lightNine p l s light)

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
