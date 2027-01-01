import LaneBudget
import ExclusiveCharge
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate}
theorem laneEngaged (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    let A : Int := (engaged t gs (absent t gs)).length
    let q : Int := (absent t gs).length
    let Z := stat t gs weightedU
    let K : Int := ((absent t gs).flatMap (bill t)).length
    Z ≤ 3*A ∧ Z ≤ 2*A + (saturated t gs (absent t gs)).length ∧ K ≤ wide t * (q-A) := by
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
  exact u

theorem prices (ok : Run t gs) (fr : Fresh gs) (r : overflowAt t gs ≤ 1) :
    let q : Int := (absent t gs).length
    let k := Y gs + HH t gs - needBits t
    let Z := stat t gs weightedU
    let I := stat t gs plain
    let F := stat t gs isFull
    Z ≤ 2*q+limitS t ∧ I ≤ 2*q+limitS t+k ∧ 2*Z+F ≤ 4*q+limitF t ∧ 2*I+F ≤ 4*q+limitF t+2*k := by
  have a := globalColors ok fr
  have v := (laneEngaged ok.1 fr t).2
  have g := splitStat t gs
  have h := budget ok.1 fr r
  have k : (engaged t gs (absent t gs)).length ≤ (absent t gs).length := List.length_filter_le _ _
  dsimp only at h v ⊢
  unfold incidenceRank at g
  unfold stat at *
  cases t <;> simp only [wide,if_true,Bool.false_eq_true,if_false] at v <;> omega
end
#print axioms MC.Lane.prices
end MC.Lane
