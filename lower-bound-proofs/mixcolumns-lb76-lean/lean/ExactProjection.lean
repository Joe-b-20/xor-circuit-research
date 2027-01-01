import TwelveInput

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open MC.Bipolar (distinctKeys)
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
variable {F : List Gate}

/-- Count distinct nonzero restricted masks on all wires, including the twelve inputs. -/
def allKeys (F : List Gate) := (distinctKeys key (wires F)).filter (· != 0)

private theorem countedOnce (L : Word) :
    (distinctKeys key L).length + excess L = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have iff : key x ∈ distinctKeys key xs ↔ key x ∈ xs.map key := by
      rw [MC.Bipolar.spec,List.mem_map]
    rw [distinctKeys,excess]
    by_cases j : key x ∈ xs.map key <;> simp only [iff,j,if_true,if_false,List.length_cons] <;> omega

theorem census (ok : Computes F) :
    (allKeys F).length + over F = (F.filter charged).length + 12 := by
  let V := distinctKeys key (base F)
  have a : allKeys F ⊆ V := by
    intro y m
    obtain ⟨h,n⟩ := List.mem_filter.mp m
    obtain ⟨v,w,rfl⟩ := (MC.Bipolar.spec ..).mp h
    have e := rootOfVisible ok w (fun t => bne_iff_ne.mp n ((keyZero _).mp t))
    exact (MC.Bipolar.spec ..).mpr (List.mem_map.mp e)
  have b : V ⊆ allKeys F := by
    intro y m
    obtain ⟨x,h,rfl⟩ := (MC.Bipolar.spec ..).mp m
    have fact : x ∈ wires F ∧ ¬ Triple.quiet x := by
      rcases List.mem_append.mp h with t|t
      · obtain ⟨g,mg,rfl⟩ := List.mem_map.mp t
        obtain ⟨k,z⟩ := List.mem_filter.mp mg
        exact ⟨tailVal (List.mem_map_of_mem k),by
          have := (Bool.and_eq_true_iff.mp z).1
          simpa using this⟩
      exact ⟨List.mem_append_right _ (List.mem_filter.mp t).1,by simpa using (List.mem_filter.mp t).2⟩
    exact List.mem_filter.mpr ⟨MC.Bipolar.mem key fact.1,
      bne_iff_ne.mpr (fun e => fact.2 ((keyZero _).mpr e))⟩
  have eq : (allKeys F).length = V.length := Nat.le_antisymm
    (subLen ((MC.Bipolar.nodup ..).filter _) a) (subLen (MC.Bipolar.nodup ..) b)
  rw [eq,over,show V = distinctKeys key (base F) from rfl,countedOnce,base,List.length_append,
    List.length_map,show (inputs.filter (fun x => !Triple.quiet x)).length = 12 by decide +kernel]
  rfl

/-- The 20 prescribed outputs and the 12 inputs force at least 14 other
    nonzero projected masks, independent of order or repetitions. -/
theorem lower46 (ok : Computes F) : 46 ≤ (allKeys F).length := by
  have := census ok
  have := overCost34 ok
  omega

theorem exactCounts :
    (∀ F, Computes F → 46 ≤ (allKeys F).length ∧ 48 ≤ visible F) ∧
    (∃ F, Computes F ∧ (allKeys F).length = 46 ∧ visible F = 48) := by
  refine ⟨fun _ h => ⟨lower46 h,by have := visible48 h;omega⟩,?_⟩
  obtain ⟨h,_,c,r,_,v⟩ := lift34Counts
  exact ⟨lift34,h,by have := census h;omega,v⟩

#print axioms exactCounts
end MC.Cut.Strip.Fold.Triad.Exterior
