import LaneUnion
import ZeroLoss
namespace MC.Next
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 4000000
noncomputable section
variable {gs : List Gate}

theorem pinned (ok : Run false gs) (fr : Fresh gs) (n : gs.length = 76)
    (q : (absent false gs).length = 7) (x : X gs = score false gs + 22)
    (l : Y gs + HH false gs ≤ 2) :
    0 < (loaded false gs).length ∧ penalty false gs (helpers false gs) = 0 ∧
    Five.bill false gs (helpers false gs) = 36 ∧ slack false gs = 0 ∧
    (bills false gs).length = 2*(pale gs).length := by
  have f := fullBudget ok.1 fr false
  obtain ⟨a,b⟩ := labelCounts ok.1 fr false
  have cap : stat false gs isFull ≤ 8 := by omega
  have y : stat false gs isFull + ((loaded false gs).length : Int) ≤ 9 := by
    by_cases p : 0 < (loaded false gs).length
    · have z := unionBudget ok.1 fr false p
      change _ ≤ (10 : Int) at z
      omega
    omega
  have g := helpCount ok fr
  have m := minimumContacts ok fr
  have j := lossFormula false gs (helpers false gs)
  have r := (atZero ok.1 fr q (List.Subset.refl _)).1
  have p := Five.packing ok.1 fr false
  rw [q,show Five.limit 7 = 36 by decide] at p
  have S := (splitStat false gs).1
  have C := globalColors ok fr
  have E := (laneEngaged ok.1 fr false).2
  have L : (engaged false gs (absent false gs)).length + (pale gs).length =
      (absent false gs).length := Five.splitLength _ (fun e => decide (neighbors false gs e ≠ []))
  simp only [incidenceRank,stat,needBits,wide,Bool.false_eq_true,if_false,slack,bills,loaded] at *
  omega

theorem sevenBarrier (ok : Run false gs) (fr : Fresh gs) (n : gs.length = 76)
    (q : (absent false gs).length = 7) (x : X gs = score false gs + 22)
    (l : Y gs + HH false gs ≤ 2) : False := by
  obtain ⟨a,b,c,s,k⟩ := pinned ok fr n q x l
  obtain ⟨d,e⟩ := (atZero ok.1 fr q (List.Subset.refl _)).2 b
  have edge := holeCount ok.1 fr false
  rw [q] at edge
  have u : vacancies false gs ≤ 6 := by unfold vacancies;omega
  have z := noDark ok fr q d u s
  have r : 3 ≤ (pale gs).length := by
    change Y gs + HH false gs + stat false gs dark + (bills false gs).length - (8 : Int) = 0 at s
    omega
  obtain ⟨v,i⟩ := List.exists_mem_of_length_pos a
  have m : v ∈ absent false gs := (List.mem_filter.mp i).1
  have w : (absent false gs).Nodup := (evenND fr).filter _
  have h := allHeavy ok fr k
  have sub : pale gs ⊆ absent false gs := fun _ j => (List.mem_filter.mp j).1
  have nv : v ∉ pale gs := by
    intro j
    have p : neighbors false gs v = [] := by simpa [pale] using (List.mem_filter.mp j).2
    have t := of_decide_eq_true (List.mem_filter.mp i).2
    rw [localZ,p] at t
    simp [total] at t
  have deb := remove (t:=false) (gs:=gs) w m (w.filter _) sub nv
    (fun y j => incompatible ok.1 fr i (h y j))
  have len := List.length_erase_of_mem m
  have rest := outsideClique (t:=false) (Q:=(absent false gs).erase v)
    ok.1 fr (fun _ j => (d _ j).2) (fun _ j => List.mem_of_mem_erase j) (w.erase _) (by omega)
  unfold pale at r
  unfold vacancies at u
  omega

end
#print axioms MC.Next.sevenBarrier
end MC.Next
