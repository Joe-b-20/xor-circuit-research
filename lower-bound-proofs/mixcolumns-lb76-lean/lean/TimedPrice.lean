import FeedbackSigns
import OutsideSeven
import Emit
import TightSpare
import ForestBudget
import GatePrices
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open Exterior (labels edge)
open Seventh (incoming)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x : Mask}

theorem labelQuiet (p : Valid F) (j : x ∈ Exterior.labels F) : x ∈ wires F ∧ Triple.quiet x := by
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp j
  obtain ⟨i,h⟩ := List.mem_filter.mp k
  have o := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  unfold Exterior.edge
  split
  · exact ⟨allWires p.ok.1 i (by simp [eqn]),by assumption⟩
  next no => exact ⟨allWires p.ok.1 i (by simp [eqn]),o.resolve_left no⟩

/-- This bound does not assume a size cap, an independent list of entry
labels, or a ban on using earlier outputs as operands. -/
theorem entryAux (p : Valid F) (cl : Clean F [5,6,7]) (sp : ordinarySpare F)
    (ex : primary (col 2) ⊆ (exits2 F).map val) (n : (Exterior.roots F).Nodup) :
    18 ≤ (F.filter incoming).length + (F.filter aux2).length := by
  obtain ⟨L,U,eq,a,b,c,d,len,k,j⟩ := Exterior.timedPaths p ex n
  have w : ∀ a ∈ L, a.2 ∈ wires F ∧ Triple.quiet a.2 :=
    fun _ m => labelQuiet p (by rw [←eq]; exact List.mem_map_of_mem m)
  obtain ⟨T,V,r,t,g,y,price,span⟩ := emit p cl sp w j k
  rw [eq] at span
  have z := sevenOutside p r span
  have sig (i : Nat) : reads (atBit T i) = columnSig i :=
    (sameReads y i).trans (actualReads a b c d i)
  have u := feedbackBound t r g sig
  have size := congrArg List.length eq
  rw [Exterior.labels,List.length_map,List.length_map] at size
  omega

def full (F : List Gate) := Joint.paid F 1 + Joint.paid F 2 + (spare F).length +
    (if Joint.paid F 4 = 0 then 0 else 1)

/-- Bound on the actual number of non-entry visible gates. -/
theorem lowInterior (p : Valid F) (cl : Clean F [5,6,7]) (cl' : Clean F [5,6])
    (sp : ordinarySpare F) (cap : (F.filter aux2).length ≤ 2)
    (n : (Exterior.roots F).Nodup) :
    44 + (F.filter Exterior.charged).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  have e := entryAux p cl sp (quietExits p cl sp cap) n
  have u := visibleSpare p cl' sp
  have w := Seventh.counts F
  have b := auxCount p cl
  have a : (bank F).length = Joint.paid F 1 + Joint.paid F 2 + (spare F).length := by
    unfold bank Joint.paid;simp only [List.length_map,List.length_append]
  rw [Exterior.split_charge]
  omega

theorem ordinaryLimit (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (sp : ordinarySpare F) : full F ≤ 1 ∧
    ((Exterior.roots F).Nodup → (F.filter Exterior.charged).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ 32 ∧ 11 ≤ (F.filter Triple.helper).length) := by
  have cl := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have cl' := cleanOf F (by decide : [5,6] ⊆ positions) s (by decide)
  have b := (rankRise p cl l).2.1
  have t := auxCount p cl
  have cap : (F.filter aux2).length ≤ 2 := by omega
  constructor
  · apply Nat.le_of_not_gt;intro h
    obtain ⟨ex,n,num⟩ := tightSpare p l s sp h
    have := entryAux p cl sp ex n
    omega
  intro n
  have := lowInterior p cl cl' sp cap n
  refine ⟨by omega,?_⟩
  rw [Exterior.split_charge] at this
  have := (Exterior.baseCost p).2
  by_cases z : (F.filter Triple.helper).length ≤ 10
  · have := (Exterior.baseCost p).2 z;omega
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
