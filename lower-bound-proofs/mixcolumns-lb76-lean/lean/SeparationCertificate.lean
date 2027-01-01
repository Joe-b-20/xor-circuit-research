import CleanClose
import GuardStrength
import SeparateHelpers
import QuietPair96

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoHoles (aux2)
open Seventh (incoming)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- The parity bound keeps the repeated-key count of the submitted list,
    including redundant gates. -/
theorem evenSubmitted (ok : Computes F) (e : evenActive F) :
    over F + 34 ≤ (F.filter charged).length := by
  have run0 : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨H,h,c,_,s⟩ := Core.assembleSub run0 (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  obtain ⟨G,v,_,t⟩ := sub (show Valid H from ⟨h,c⟩)
  have inclG := t.trans (((s.filter charged).map val).map key)
  have par : ∀ g ∈ G.filter charged, Triple.act (val g) → TwoGap.Shear.odd (val g) = false := by
    intro g m j
    obtain ⟨x,q,d⟩ := List.mem_map.mp (inclG.subset (List.mem_map_of_mem m))
    obtain ⟨u,f,rfl⟩ := List.mem_map.mp q
    rw [←d,oddKey]
    rw [←d,actKey] at j
    exact e _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp f).1)) j
  have w := evenCharge34 v par
  let Y := inputs.filter (fun x => !Triple.quiet x)
  have eq : Y.map key = Y := by native_decide
  have nd : ((G.filter charged).map val ++ Y).Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (wiresND v.fr)
  have incl : ((G.filter charged).map val ++ Y) ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append inclG (List.Sublist.refl Y)).subset
  have q := countExcess nd incl
  change ((G.filter charged).map val ++ Y).length + over F ≤
      ((F.filter charged).map val ++ Y).length at q
  simp only [List.length_append,List.length_map] at q
  omega

/-- At most eleven live helpers entails the same charged bound. -/
theorem elevenSubmitted (ok : Computes F) (n : (F.filter Triple.helper).length ≤ 11) :
    over F + 34 ≤ (F.filter charged).length := by
  by_cases h : (F.filter Triple.helper).length ≤ 10
  · exact evenSubmitted ok (fun _ m u => TwoGap.Shear.even ok h m u)
  obtain ⟨G,v,w,q⟩ := overWitness ok
  by_cases k : (G.filter Triple.helper).length ≤ 10
  · have e := even34 v (fun _ m u => TwoGap.Shear.even v.ok k m u)
    omega
  rw [split_charge] at q
  have := elevenHigh v (by omega)
  have := Triple.sixteen v
  have := Triple.extraCost G
  omega

def Guard (F : List Gate) := evenActive F ∨ (F.filter Triple.helper).length ≤ 11

theorem guarded (ok : Computes F) (h : Guard F) :
    over F + 34 ≤ (F.filter charged).length ∧
    over F + 48 + cost (captured F localRows).length ≤ visible F ∧
    51 ≤ visible F + (F.filter aux2).length := by
  have c := h.elim (evenSubmitted ok) (elevenSubmitted ok)
  have d := visiblePartition F
  have t := (table ok).1
  by_cases u : 51 ≤ visible F + (F.filter aux2).length
  · exact ⟨c,by omega,u⟩
  have low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16 := by omega
  have a := (exactJoint ok low).1
  have r0 := (exactJoint ok low).2.2.1
  have b := (exactJoint ok low).2.2.2.1
  have run0 : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨G,l,k,_,s⟩ := Core.assembleSub run0 (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have v : Valid G := ⟨l,k⟩
  have ev : ¬ evenActive F := by
    intro e
    have inc : wires G ⊆ wires F :=
      (List.Sublist.append (s.map val) (List.Sublist.refl _)).subset
    have eg : evenActive G := fun _ m => e _ (inc m)
    have gg := even34 v eg
    have incI := (s.filter incoming).length_le
    have incC := (s.filter charged).length_le
    have incA := (s.filter aux2).length_le
    by_cases m : over G + (G.filter incoming).length + (G.filter aux2).length ≤ 16
    · have := (focused35 v m).2 eg
      omega
    omega
  have n := h.resolve_left ev
  have := oddElevenSubmitted ok n ev
  omega

theorem smallSubtotal (ok : Computes F) (l : visible F + (F.filter aux2).length ≤ 50) :
    ¬evenActive F ∧ 12 ≤ (F.filter Triple.helper).length ∧ 28 ≤ (F.filter Triple.live).length := by
  have y : ¬Guard F := fun h => by have := (guarded ok h).2.2;omega
  have a : ¬evenActive F := fun h => y (.inl h)
  have n : 12 ≤ (F.filter Triple.helper).length := Nat.le_of_not_gt fun v => y (.inr (by omega))
  have run0 : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run0 (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have w := Nat.le_trans (Triple.sixteen (show Valid G from ⟨h,c⟩)) (s.filter _).length_le
  have := Triple.extraCost F
  exact ⟨a,n,by omega⟩

theorem even51 (ok : Computes F) (h : evenActive F) :
    over F + 34 ≤ (F.filter charged).length ∧
    over F + 48 + cost (captured F localRows).length ≤ visible F ∧
    51 ≤ visible F + (F.filter aux2).length :=
  guarded ok (.inl h)

end
end MC.Cut.Strip.Fold.Triad.Exterior

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
open TwoHoles (aux2)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate}

/-- Three route conditions each exclude size 76. -/
theorem clean77Submitted (ok : Computes F)
    (h : Clean F [5,6,7] ∨ Clean F [2,5] ∨ Clean F [2,6]) : 77 ≤ F.length := by
  rcases h with h|h
  · apply Nat.le_of_not_gt
    intro l
    exact Nat.not_le_of_gt l (clean567_77
      (MinimumValid ⟨ok,fun _ w => Nat.le_trans (by omega) (MC.unrestricted76 w)⟩) h)
  exact QuietRoutes.cleanPair77 ok h

theorem no023 (ok : Computes F) (s : affected F = [0,2,3]) : 77 ≤ F.length := by
  have sub : affected F ⊆ [0,2,3] := by rw [s];decide
  exact clean77Submitted ok (.inl (cleanOf F (by decide : [5,6,7] ⊆ positions) sub (by decide)))

theorem at76 (ok : Computes F) (l : F.length ≤ 76) :
    (2 ∈ affected F ∨ 5 ∈ affected F ∧ 6 ∈ affected F) ∧
    (5 ∈ affected F ∨ 6 ∈ affected F ∨ 7 ∈ affected F) ∧
    (Clean F [5,6] → 2 ∈ branchBlocks F) := by
  refine ⟨QuietRoutes.required ok l,?_,TwoHoles.forcedBranch ok l⟩
  apply Classical.byContradiction;intro bad
  simp only [not_or] at bad
  obtain ⟨a,b,c⟩ := bad
  have cl : Clean F [5,6,7] := cleanOf F (by decide) (List.Subset.refl _) (by
    intro j m;simp at m;rcases m with rfl|rfl|rfl
    · exact a
    · exact b
    exact c)
  have := clean77Submitted ok (.inl cl)
  omega

end
end MC.Cut.Strip.Fold.Triad.Core
