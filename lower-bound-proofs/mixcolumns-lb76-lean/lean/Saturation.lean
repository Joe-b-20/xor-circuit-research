import Detection
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4500000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {l h j k : Mask}

def localZ (t : Bool) (gs : List Gate) (l : Mask) :=
  total t gs (neighbors t gs l) (fun r _ => extraR r)
def saturated (t : Bool) (gs : List Gate) (Q : Word) :=
  Q.filter fun l => decide (localZ t gs l = 3)

theorem checkA {S : List Bundle} {W : List Word} {A B : Bundle} (pass : goodMenu W S = true)
    (c : A ∈ choices S 3) (d : B ∈ choices S 2) (n : (A ++ B).Nodup) : routeA W A B = true := by
  have p := (Bool.and_eq_true _ _).mp pass |>.1
  have z := List.all_eq_true.mp (List.all_eq_true.mp p _ c) _ d
  simpa [n] using z

theorem checkB {S : List Bundle} {W : List Word} {A B C : Bundle} (pass : goodMenu W S = true)
    (d : A ∈ choices S 2) (e : B ∈ choices S 2) (g : C ∈ choices S 2)
    (n : (A ++ B).Nodup) (n3 : (A ++ B ++ C).Nodup)
    (nz : reduceWord (A ++ B ++ C).flatten ≠ []) :
    (routeB W A B C = true ∨ routeB W A C B = true) ∨ routeB W B C A = true := by
  have p := (Bool.and_eq_true _ _).mp pass |>.2
  have z := List.all_eq_true.mp (List.all_eq_true.mp p _ d) _ e
  simp only [n,decide_true,Bool.not_true,Bool.false_or] at z
  have r := List.all_eq_true.mp z _ g
  simpa only [n3,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    List.isEmpty_iff,nz,false_or] using r

theorem caseA (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (i : h ∈ neighbors t gs l) (u : j ∈ neighbors t gs l) (ne : h ≠ j)
    (a : rCount t gs h = 3) (b : rCount t gs j = 2) : Marked t gs l := by
  have c := clusterChoice wf fr m i
  have d := clusterChoice wf fr m u
  rw [a] at c
  rw [b] at d
  have n : (cluster t gs l h ++ cluster t gs l j).Nodup := by
    simpa using chosenND wf fr m (H:=[h,j]) (by simp [ne]) (by simp [i,u])
  exact marksA m i u ne (checkA (menuGood t l) c d n)

theorem caseB (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (i : h ∈ neighbors t gs l) (u : j ∈ neighbors t gs l) (v : k ∈ neighbors t gs l)
    (nd : [h,j,k].Nodup)
    (a : rCount t gs h = 2) (b : rCount t gs j = 2) (c : rCount t gs k = 2) :
    Marked t gs l := by
  have d := clusterChoice wf fr m i
  have e := clusterChoice wf fr m u
  have g := clusterChoice wf fr m v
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
  have r := checkB (menuGood t l) d e g n n3 nz
  rcases r with (r|r)|r
  · exact marksB m i u v hj c r
  · exact marksB m i v u hk b r
  exact marksB m u v i jk a r

theorem toMarker (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (sat : localZ t gs l = 3) : Marked t gs l := by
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
      (valH : total t gs H (fun r _ => extraR r) = 3) : Marked t gs l := by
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

def capacity (t : Bool) : Nat := if t then 6 else 3
theorem saturationCap (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (saturated t gs (absent t gs)).length ≤ capacity t := by
  have eq : (markerWords t).length = capacity t := by cases t <;> rfl
  rw [← eq]
  have n : (saturated t gs (absent t gs)).Nodup := ((evenND fr).filter _).filter _
  apply numberBy n (Detect t gs)
  · intro x i
    obtain ⟨a,b⟩ := List.mem_filter.mp i
    exact toMarker wf fr a (of_decide_eq_true b)
  intro x i y _ w p q
  exact identified wf fr (List.mem_filter.mp i).1 p q

def weightK (t : Bool) : Int := if t then 2 else 1

theorem saturationCut (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    stat t gs weightedU + weightK t * ((absent t gs).flatMap (bill t)).length ≤
    2 * ((absent t gs).length : Int) + capacity t := by
  have aux (Q : Word) (s : Q ⊆ absent t gs) :
      volume t gs (helpers t gs) Q + weightK t * (Q.flatMap (bill t)).length ≤
        2 * (Q.length : Int) + (saturated t gs Q).length := by
    induction Q with
    | nil => simp [volume,saturated]
    | cons x Q ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      specialize ih b
      have cap := perLabel wf fr a
      have pay : weightK t * (bill t x).length ≤ 2 := by
        have h := capBill t x
        cases t <;> simp [weightK,wide] at h ⊢ <;> omega
      have changeZ : volume t gs (helpers t gs) (x::Q) =
          localZ t gs x + volume t gs (helpers t gs) Q := by simp [volume,localZ,related,neighbors]
      have step : saturated t gs (x::Q) =
          if localZ t gs x = 3 then x::saturated t gs Q else saturated t gs Q := by
        simp [saturated,List.filter_cons]
      have z : localZ t gs x ≤ 3 := by unfold localZ;dsimp only at cap;omega
      rw [step,changeZ,List.flatMap_cons,List.length_append,Int.natCast_add,Int.mul_add,List.length_cons]
      by_cases e : neighbors t gs x = []
      · have k : localZ t gs x = 0 := by rw [localZ,e];rfl
        rw [k,if_neg (by decide)]
        omega
      rw [(sixClaims wf fr a).2 e,List.length_nil,Int.natCast_zero,Int.mul_zero]
      split <;> (try simp only [List.length_cons]) <;> omega
  have r := aux _ (List.Subset.refl _)
  rw [distribute] at r
  exact Int.le_trans r (Int.add_le_add_left (Int.ofNat_le.mpr (saturationCap wf fr t)) _)

#print axioms MC.Reverse.saturationCut
end
end MC.Reverse
