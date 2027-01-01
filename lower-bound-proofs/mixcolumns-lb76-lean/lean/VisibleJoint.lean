import MergeTight
import AuxFour
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
open TwoHoles Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate}

/-- If incoming edges and quiet auxiliaries cost at most fifteen,
there is no auxiliary and at least one effective repetition. -/
theorem jointValid (p : Valid F) :
    16 ≤ effective F + (F.filter incoming).length + (F.filter aux2).length := by
  apply Nat.le_of_not_gt
  intro h
  have t := smallAux p (by omega)
  have := fourAux p
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (exits2 F).length by omega)
  have := fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  have z : (F.filter aux2).length = 0 := by omega
  have sp : quietAux F := by
    intro u k
    have := List.length_pos_of_mem k
    omega
  have out := quietExitsAux p sp t
  obtain ⟨D,j,_,price⟩ := originalPrice p sp out
  rw [List.length_eq_zero_iff.mp (show D.length = 0 by omega),noChanges,List.length_nil] at price
  omega

theorem overSublist (s : G.Sublist F) : over G ≤ over F := by
  have h : (base G).Sublist (base F) :=
    List.Sublist.append ((s.filter charged).map val) (List.Sublist.refl _)
  exact excessSub h

/-- Counts on the original list, without any freshness assumption. -/
theorem jointOver (ok : Computes F) :
    16 ≤ over F + (F.filter incoming).length + (F.filter aux2).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have v : Valid G := ⟨h,c⟩
  have := jointValid v
  have := (compareRepeats G).1
  have := overSublist s
  have := (s.filter incoming).length_le
  have := (s.filter aux2).length_le
  omega

theorem jointUnrestricted (ok : Computes F) :
    47 ≤ visible F + (F.filter aux2).length ∧
    ((F.filter Triple.helper).length ≤ 10 → 49 ≤ visible F + (F.filter aux2).length) := by
  have := jointOver ok
  obtain ⟨a,b⟩ := overVisible ok
  exact ⟨by omega,fun t => by have := b t;omega⟩

#print axioms jointValid
#print axioms jointOver
#print axioms jointUnrestricted
end
end MC.Cut.Strip.Fold.Triad.Exterior
