import StampTable
import ReadingStamp
namespace MC.PrivateHelper
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4500000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {l h j k : Mask}

theorem caseA (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (i : h ∈ neighbors t gs l) (u : j ∈ neighbors t gs l) (ne : h ≠ j)
    (a : rCount t gs h = 3) (b : rCount t gs j = 2) : Owner t gs l := by
  have c := taggedChoice wf fr m i
  have d := taggedChoice wf fr m u
  rw [a] at c
  rw [b] at d
  have n : (cluster t gs l h ++ cluster t gs l j).Nodup := by
    simpa using chosenND wf fr m (H:=[h,j]) (by simp [ne]) (by simp [i,u])
  exact ⟨j,u,b,singleton (marksA m i u ne (checkA (good t l) c d n))⟩

theorem caseB (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (i : h ∈ neighbors t gs l) (u : j ∈ neighbors t gs l) (v : k ∈ neighbors t gs l)
    (nd : [h,j,k].Nodup)
    (a : rCount t gs h = 2) (b : rCount t gs j = 2) (c : rCount t gs k = 2) :
    Owner t gs l := by
  have d := taggedChoice wf fr m i
  have e := taggedChoice wf fr m u
  have g := taggedChoice wf fr m v
  rw [a] at d
  rw [b] at e
  rw [c] at g
  have sub : [h,j,k] ⊆ neighbors t gs l := by simp [i,u,v]
  obtain ⟨⟨hj,hk⟩,jk⟩ := (show (h ≠ j ∧ h ≠ k) ∧ j ≠ k by simpa using nd)
  have n : (cluster t gs l h ++ cluster t gs l j).Nodup := by
    simpa using chosenND wf fr m (H:=[h,j]) (by simp [hj]) (by simp [i,u])
  have nz := chosenSix wf fr m nd sub (by simp [clusterSize,a,b,c])
  have n3 := chosenND wf fr m nd sub
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,← List.append_assoc] at nz n3
  have r := checkB (good t l) d e g n n3 nz
  have read {x : Mask} (d : directs t x (cluster t gs l h) (cluster t gs l j)
      (cluster t gs l k)) : Detect t gs l (stamp t x) := by
    apply singleton
    simp only [directs,routeAny,Bool.or_eq_true] at d
    rcases d with (r|r)|r
    · exact marksB m i u v hj c r
    · exact marksB m i v u hk b r
    exact marksB m u v i jk a r
  rcases r with (r|r)|r
  · exact ⟨h,i,a,read r⟩
  · exact ⟨j,u,b,read r⟩
  exact ⟨k,v,c,read r⟩

theorem ownerExists (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (sat : localZ t gs l = 3) : Owner t gs l := by
  have bound (H : Word) (s : H ⊆ neighbors t gs l) :
      (H.length : Int) ≤ total t gs H (fun r _ => extraR r) := by
    induction H with
    | nil => exact Int.le_refl 0
    | cons x H ih =>
      obtain ⟨i,u⟩ := List.cons_subset.mp s
      specialize ih u
      have r := (neighborOK i).2.1
      rw [total_cons,List.length_cons]
      unfold extraR at *
      omega
  have n : (neighbors t gs l).Nodup := ((ndOdd fr).filter _).filter _
  have f (H : Word) (s : H ⊆ neighbors t gs l) (nd : H.Nodup)
      (valH : total t gs H (fun r _ => extraR r) = 3) : Owner t gs l := by
    have lim (x) (mx : x ∈ H) : 2 ≤ rCount t gs x ∧ rCount t gs x ≤ 3 :=
      ⟨(neighborOK (s mx)).2.1,(repLimit wf fr (neighborOK (s mx)).1).1⟩
    have len := bound H s
    have zero : total t gs [] (fun r _ => extraR r) = 0 := rfl
    match H with
    | [] => omega
    | [x] =>
      have r := lim x (by simp)
      rw [total_cons,zero] at valH
      unfold extraR at valH
      omega
    | [x,y] =>
      have r := lim x (by simp)
      have q := lim y (by simp)
      have ne : x ≠ y := by simpa using nd
      rw [total_cons,total_cons,zero] at valH
      unfold extraR at valH
      obtain ⟨mx,my⟩ := (show x ∈ neighbors t gs l ∧ y ∈ neighbors t gs l by simpa using s)
      by_cases j : rCount t gs x = 3
      · exact caseA wf fr m mx my ne j (by omega)
      exact caseA wf fr m my mx (Ne.symm ne) (by omega) (by omega)
    | [x,y,z] =>
      have r := lim x (by simp)
      have q := lim y (by simp)
      have p := lim z (by simp)
      rw [total_cons,total_cons,total_cons,zero] at valH
      unfold extraR at valH
      exact caseB wf fr m (s (by simp : x ∈ [x,y,z])) (s (by simp : y ∈ [x,y,z]))
        (s (by simp : z ∈ [x,y,z])) nd (by omega) (by omega) (by omega)
    | _::_::_::_::_ => simp only [List.length_cons] at len;omega
  exact f _ (List.Subset.refl _) n sat

end
#print axioms MC.PrivateHelper.ownerExists
end MC.PrivateHelper
