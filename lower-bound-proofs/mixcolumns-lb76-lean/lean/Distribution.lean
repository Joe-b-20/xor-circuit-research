import Neighbors
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4000000
noncomputable section
open Classical

variable {t : Bool} {gs : List Gate} {H : Word} {l : Mask}

def related (t : Bool) (gs : List Gate) (l : Mask) (H : Word) :=
  H.filter fun h => decide (2 ≤ rCount t gs h ∧ Touch gs (core t) h l)
def fullN (t : Bool) (gs : List Gate) (H : Word) :=
  H.filter fun h => decide (rCount t gs h = 3)

theorem claimsBound (wf : wellFormed gs) (fr : Fresh gs) (s : H ⊆ helpers t gs) :
    2 * total t gs H (fun r _ => extraR r) ≤ (claims t gs H).length + ((fullN t gs H).length : Int) := by
  induction H with
  | nil => simp [total,claims,fullN]
  | cons h H ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp s
    specialize ih b
    have := (repLimit wf fr a).1
    simp only [claims,fullN,List.flatMap_cons,List.length_append,List.length_map,
      total_cons,List.filter_cons,decide_eq_true_eq,extraR,rCount] at ih ⊢
    split <;> simp only [Int.natCast_add,List.length_cons,Int.natCast_one] <;> omega

theorem perLabel (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs) :
    let z := total t gs (neighbors t gs l) (fun r _ => extraR r)
    let k : Int := (bill t l).length
    z + k ≤ 3 ∧ 2*z+3*k ≤ 6 := by
  obtain ⟨p,q⟩ := sixClaims wf fr m
  have n : (fullN t gs (neighbors t gs l)).Nodup := (((ndOdd fr).filter _).filter _).filter _
  have unique : (fullN t gs (neighbors t gs l)).length ≤ 1 := by
    let A := fullN t gs (neighbors t gs l)
    have f (x) (mx : x ∈ A) : Full gs (core t) x ∧ Touch gs (core t) x l := by
      obtain ⟨i,j⟩ := List.mem_filter.mp mx
      obtain ⟨u,_,v⟩ := neighborOK i
      exact ⟨(repLimit wf fr u).2 (of_decide_eq_true j),v⟩
    by_cases pos : ∃ x, x ∈ A
    · obtain ⟨x,i⟩ := pos
      apply subLen (ys:=[x]) n
      intro y k
      exact List.mem_singleton.mpr (exclusive wf fr (f y k).1 (f x i).1 (f y k).2 (f x i).2)
    have a : A = [] := by
      apply Classical.byContradiction;intro k
      exact pos (List.exists_mem_of_ne_nil _ k)
    change A.length ≤ 1
    simp [a]
  have s : neighbors t gs l ⊆ helpers t gs := fun _ i => (neighborOK i).1
  have k := claimsBound wf fr s
  dsimp only
  by_cases e : neighbors t gs l = []
  · rw [e,show total t gs [] (fun r _ => extraR r) = 0 by rfl]
    have := capBill t l
    have : wide t ≤ 2 := by unfold wide;split <;> decide
    omega
  rw [q e,List.length_nil]
  omega

def volume (t : Bool) (gs : List Gate) (H Q : Word) :=
  (Q.map fun l => total t gs (related t gs l H) (fun r _ => extraR r)).sum

theorem distribute (t : Bool) (gs : List Gate) (H : Word) :
    volume t gs H (absent t gs) = total t gs H weightedU := by
  induction H with
  | nil =>
    generalize absent t gs = Q
    induction Q with
    | nil => rfl
    | cons x Q ih => simp [volume,related,total] at ih ⊢;exact ih
  | cons h H ih =>
    have row (Q : Word) : volume t gs (h::H) Q =
        weightedU (rCount t gs h) (links t gs h Q).length + volume t gs H Q := by
      induction Q with
      | nil => simp [volume,weightedU,links]
      | cons l Q q =>
        have step (P : Word) : volume t gs P (l::Q) =
            total t gs (related t gs l P) (fun r _ => extraR r) + volume t gs P Q := by simp [volume]
        rw [step,step,q]
        have link : links t gs h (l::Q) =
            if Touch gs (core t) h l then l::links t gs h Q else links t gs h Q := by
          simp [links,List.filter_cons]
        have rel : related t gs l (h::H) = if 2 ≤ rCount t gs h ∧ Touch gs (core t) h l
            then h::related t gs l H else related t gs l H := by simp [related,List.filter_cons]
        rw [link,rel]
        by_cases j : 2 ≤ rCount t gs h
        · by_cases k : Touch gs (core t) h l <;>
            simp [j,k,total_cons,weightedU,Int.mul_add] <;> omega
        have z : extraR (rCount t gs h) = 0 := by unfold extraR;omega
        simp [j,weightedU,z]
    rw [row,total_cons]
    unfold uCount missLinks
    rw [ih]

theorem aggregate (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    let z := stat t gs weightedU
    let k : Int := ((absent t gs).flatMap (bill t)).length
    let q : Int := (absent t gs).length
    z+k ≤ 3*q ∧ 2*z+3*k ≤ 6*q := by
  have aux (Q : Word) (s : Q ⊆ absent t gs) :
      let z := volume t gs (helpers t gs) Q
      let k : Int := (Q.flatMap (bill t)).length
      z+k ≤ 3*(Q.length : Int) ∧ 2*z+3*k ≤ 6*(Q.length : Int) := by
    induction Q with
    | nil => simp [volume]
    | cons l Q ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      specialize ih b
      have p := perLabel wf fr a
      simp only [volume,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
        List.length_cons,related,neighbors] at p ih ⊢
      omega
  have r := aux _ (List.Subset.refl _)
  dsimp only at r
  rw [distribute] at r
  exact r

end
end MC.Reverse
