import Accounts
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate}

/-- A full helper always engages the label. No two full helpers can claim it. -/
theorem fullEngaged (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (fullLabels t gs (helpers t gs)).length ≤ (engaged t gs (absent t gs)).length := by
  have dl (h : Mask) : (missLinks t gs h).Nodup := ((evenND fr).filter _).filter _
  have nd (H : Word) (d : H.Nodup) (s : H ⊆ helpers t gs) : (fullLabels t gs H).Nodup := by
    induction H with
    | nil => simp [fullLabels]
    | cons h H ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp d
      obtain ⟨m,u⟩ := List.cons_subset.mp s
      have k : (fullUse t gs h).Nodup := by unfold fullUse;split;exact dl h;simp
      simp only [fullLabels,List.flatMap_cons]
      refine List.nodup_append.mpr ⟨k,ih b u,?_⟩
      intro e i g j r
      subst g
      obtain ⟨x,y,z⟩ := List.mem_flatMap.mp j
      obtain ⟨v,_,ie⟩ := useMem wf fr m i
      obtain ⟨w,_,ix⟩ := useMem wf fr (u y) z
      have eq := exclusive wf fr v w ie ix
      exact a (eq.symm ▸ y)
  apply subLen (nd _ ((ndOdd fr).filter _) (List.Subset.refl _))
  intro e m
  obtain ⟨h,i,j⟩ := List.mem_flatMap.mp m
  obtain ⟨_,l,u⟩ := useMem wf fr i j
  have r : rCount t gs h = 3 := by
    unfold fullUse at j
    split at j
    · assumption
    contradiction
  have y : h ∈ neighbors t gs e := List.mem_filter.mpr ⟨i,decide_eq_true ⟨by omega,u⟩⟩
  exact List.mem_filter.mpr ⟨l,decide_eq_true (List.ne_nil_of_mem y)⟩

theorem fullCharge (ok : Run t gs) (fr : Fresh gs) :
    2*((fullLabels t gs (helpers t gs)).length : Int) - stat t gs dark ≤
    2*((absent t gs).length : Int) + (Y gs + HH t gs - needBits t) := by
  have a := globalColors ok fr
  have b := fullEngaged ok.1 fr t
  have v := (onEngaged ok.1 fr t).2.2
  have k : (engaged t gs (absent t gs)).length ≤ (absent t gs).length :=
    List.length_filter_le _ _
  cases t <;> simp only [wide,if_true,Bool.false_eq_true,if_false] at v <;> omega

#print axioms MC.Reverse.fullCharge
end
end MC.Reverse
