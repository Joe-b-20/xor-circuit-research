import Owner
import Accounts
namespace MC.PrivateHelper
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate}

def eligible (r u : Nat) : Int := if r = 2 ∧ 0 < u then 1 else 0

theorem available (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    ((saturated t gs (absent t gs)).length : Int) ≤ stat t gs eligible := by
  let p := fun h => decide (rCount t gs h = 2 ∧ 0 < uCount t gs h)
  have count (H : Word) : total t gs H eligible = ((H.filter p).length : Int) := by
    induction H with
    | nil => rfl
    | cons x H ih =>
      rw [total_cons,ih]
      simp only [eligible,p,List.filter_cons,decide_eq_true_eq]
      split <;> simp <;> omega
  rw [stat,count]
  have n : (saturated t gs (absent t gs)).Nodup := ((evenND fr).filter _).filter _
  apply Int.ofNat_le.mpr
  apply numberBy n (fun l h => Detect t gs l (stamp t h))
  · intro x i
    obtain ⟨a,b⟩ := List.mem_filter.mp i
    obtain ⟨h,m,r,v⟩ := ownerExists wf fr a (of_decide_eq_true b)
    obtain ⟨mh,_,u⟩ := neighborOK m
    have pos : 0 < uCount t gs h := List.length_pos_of_mem
      (show x ∈ missLinks t gs h from linkMem.mpr ⟨a,u⟩)
    exact ⟨h,List.mem_filter.mpr ⟨mh,decide_eq_true ⟨r,pos⟩⟩,v⟩
  intro x i y _ h a b
  exact identified wf fr (List.mem_filter.mp i).1 a b

theorem boundEngaged (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    let A : Int := (engaged t gs (absent t gs)).length
    let q : Int := (absent t gs).length
    let Z := stat t gs weightedU
    let K : Int := ((absent t gs).flatMap (bill t)).length
    Z ≤ 3*A ∧ Z ≤ 2*A + stat t gs eligible ∧ K ≤ wide t * (q-A) := by
  have aux (Q : Word) (s : Q ⊆ absent t gs) :
      let A : Int := (engaged t gs Q).length
      let Z := volume t gs (helpers t gs) Q
      Z ≤ 3*A ∧ Z ≤ 2*A + (saturated t gs Q).length ∧
      ((Q.flatMap (bill t)).length : Int) ≤ wide t * ((Q.length : Int)-A) := by
    induction Q with
    | nil => simp [volume,engaged,saturated]
    | cons x Q ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      specialize ih b
      dsimp only at ih ⊢
      have changeZ : volume t gs (helpers t gs) (x::Q) =
          localZ t gs x + volume t gs (helpers t gs) Q := by simp [volume,localZ,related,neighbors]
      have z : localZ t gs x ≤ 3 := by
        have v := perLabel wf fr a
        dsimp only at v;unfold localZ;omega
      have sat : saturated t gs (x::Q) =
          if localZ t gs x = 3 then x::saturated t gs Q else saturated t gs Q := by
        simp [saturated,List.filter_cons]
      have eng : engaged t gs (x::Q) =
          if neighbors t gs x ≠ [] then x::engaged t gs Q else engaged t gs Q := by
        simp [engaged,List.filter_cons]
      rw [sat,eng,changeZ,List.flatMap_cons,List.length_append,List.length_cons]
      by_cases h : neighbors t gs x = []
      · have k : localZ t gs x = 0 := by rw [localZ,h];rfl
        have lim := capBill t x
        rw [k,if_neg (show ¬ neighbors t gs x ≠ [] by simp [h]),if_neg (by decide)]
        cases t <;> simp only [wide,if_true,Bool.false_eq_true,if_false] at ih lim ⊢ <;> omega
      rw [if_pos h,(sixClaims wf fr a).2 h,List.length_nil,List.length_cons]
      split <;> cases t <;> simp only [wide,if_true,Bool.false_eq_true,if_false,List.length_cons] at ih ⊢ <;> omega
  have u := aux _ (List.Subset.refl _)
  dsimp only at u ⊢
  rw [distribute] at u
  have h := available wf fr t
  unfold stat at *
  exact ⟨u.1,by omega,u.2.2⟩

def adjusted (r u : Nat) := weightedU r u - eligible r u
def adjustedDark (r u : Nat) := adjusted r u - dark r u

theorem cost (ok : Run t gs) (fr : Fresh gs) :
    stat t gs adjusted ≤ 2*((absent t gs).length : Int) ∧
    stat t gs adjustedDark ≤ 2*((absent t gs).length : Int) + (Y gs + HH t gs - needBits t) := by
  have formula (H : Word) :
      total t gs H adjusted = total t gs H weightedU - total t gs H eligible ∧
      total t gs H adjustedDark = total t gs H adjusted - total t gs H dark := by
    induction H with
    | nil => simp [total]
    | cons x H ih =>
      simp only [total_cons,adjustedDark,adjusted]
      omega
  have z := formula (helpers t gs)
  have a := globalColors ok fr
  have v := (boundEngaged ok.1 fr t).2
  have k : (engaged t gs (absent t gs)).length ≤ (absent t gs).length :=
    List.length_filter_le _ _
  unfold stat at *
  cases t <;> simp only [wide,if_true,Bool.false_eq_true,if_false] at v <;> omega

end
#print axioms MC.PrivateHelper.available
#print axioms MC.PrivateHelper.cost
end MC.PrivateHelper
