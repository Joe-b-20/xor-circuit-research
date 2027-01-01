import ChargeBound
namespace MC.Reverse.Four
open MC.Short MC.Sharing
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

theorem special : (bill false 0x10101010).length ≤ 1 := by native_decide

noncomputable section
open Classical
variable {gs : List Gate}

def sparse (gs : List Gate) (x : Mask) :=
  decide (x ≠ 0x10101010 ∧ (users gs x).length ≤ 3 ∧ bill false x ≠ [])

def thin (gs : List Gate) := (absent false gs).filter (sparse gs)

theorem costs (wf : wellFormed gs) (fr : Fresh gs)
    (L : Word) (d : L.Nodup) (sub : L ⊆ absent false gs) :
    (L.flatMap (bill false)).length ≤
      2 * (L.filter (sparse gs)).length + (if 0x10101010 ∈ L then 1 else 0) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp d
    have i := ih nd (fun _ h => sub (List.mem_cons_of_mem _ h))
    have m := sub List.mem_cons_self
    simp only [List.flatMap_cons,List.length_append,List.filter_cons]
    by_cases e : x = 0x10101010
    · subst x
      have p := special
      rw [if_pos List.mem_cons_self]
      rw [if_neg n] at i
      split <;> (try simp only [List.length_cons]) <;> omega
    have iff : (0x10101010 : Mask) ∈ x :: L ↔ 0x10101010 ∈ L := by
      simp only [List.mem_cons,or_iff_right (Ne.symm e)]
    simp only [iff]
    by_cases u : bill false x = []
    · split <;> simp only [u,List.length_nil,List.length_cons] <;> omega
    have h : sparse gs x = true := decide_eq_true ⟨e,(ordinary wf fr m u e).2,u⟩
    rw [if_pos h,List.length_cons]
    have : (bill false x).length ≤ 2 := capBill false x
    omega

theorem thinBudget (ok : Run false gs) (fr : Fresh gs) :
    7 ≤ Y gs + HH false gs + stat false gs dark + 2 * ((thin gs).length : Int) := by
  have a := globalColors ok fr
  simp only [needBits,Bool.false_eq_true,if_false] at a
  have d : (absent false gs).Nodup := (evenND fr).filter _
  have b := costs ok.1 fr _ d (fun _ m => m)
  unfold thin
  split at b <;> omega

theorem fourThin (ok : Run false gs) (fr : Fresh gs)
    (low : Y gs + HH false gs + stat false gs dark ≤ 0) :
    4 ≤ (thin gs).length := by
  have := thinBudget ok fr
  omega

end
end MC.Reverse.Four
