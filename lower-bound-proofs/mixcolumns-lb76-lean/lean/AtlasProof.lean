import Atlas
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 950000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {l h j k : Mask}
def Live (t : Bool) (gs : List Gate) (D : Diagram) :=
  D.2.1 ∈ absent t gs ∧ Detect t gs D.2.1 (marker t D.1) ∧
  ∀ p ∈ D.2.2, p.1 ∈ neighbors t gs D.2.1 ∧ p.2.Perm (cluster t gs D.2.1 p.1)
def Included (t : Bool) (gs : List Gate) (l : Mask) :=
  ∃ D ∈ atlas t, D.2.1 = l ∧ Live t gs D

theorem collect {T : PrivateHelper.Index} {D : Diagram} {f : Mask → Group → List Diagram}
    (nonempty : (T[l]?).getD [] ≠ []) (mem : D ∈ f l ((T[l]?).getD [])) :
    D ∈ (Std.HashSet.ofList (T.toList.flatMap fun p => f p.1 p.2)).toList := by
  rw [Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem]
  cases e : T[l]? with
  | none => simp [e] at nonempty
  | some S =>
    rw [e] at mem
    exact List.mem_flatMap.mpr ⟨(l,S),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e,mem⟩

theorem relate {P : Group} (real : ∀ p ∈ P, p.1 ∈ neighbors t gs l ∧ p.2 = cluster t gs l p.1) :
    ∀ p ∈ normG P, p.1 ∈ neighbors t gs l ∧ p.2.Perm (cluster t gs l p.1) := by
  intro p i
  obtain ⟨q,w,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).subset i)
  obtain ⟨u,v⟩ := real _ w
  refine ⟨u,?_⟩
  simp only [sortP,← v]
  exact List.mergeSort_perm _ _

theorem includeGroup {P : Group} (m : l ∈ absent t gs) (a : Detect t gs l (stamp t h))
    (real : ∀ p ∈ P, p.1 ∈ neighbors t gs l ∧ p.2 = cluster t gs l p.1)
    (nonempty : (((tagged t)[l]?).getD []) ≠ [])
    (mem : diagram l h t P ∈ (formA t l (((tagged t)[l]?).getD []) ++
      formB t l (((tagged t)[l]?).getD []))) : Included t gs l := by
  exact ⟨diagram l h t P,collect (T:=tagged t) (l:=l)
    (f:=fun x S => formA t x S ++ formB t x S) nonempty mem,rfl,m,a,relate real⟩

theorem haveList {S : Group} {p : PrivateHelper.Pick} {n : Nat} (h : p ∈ select S n) : S ≠ [] := by
  rintro rfl;contradiction
theorem pickA (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (i : h ∈ neighbors t gs l) (u : j ∈ neighbors t gs l) (ne : h ≠ j)
    (a : rCount t gs h = 3) (b : rCount t gs j = 2) : Included t gs l := by
  have c := taggedChoice wf fr m i
  have d := taggedChoice wf fr m u
  rw [a] at c
  rw [b] at d
  have n : (cluster t gs l h ++ cluster t gs l j).Nodup := by
    simpa using chosenND wf fr m (H:=[h,j]) (by simp [ne]) (by simp [i,u])
  have r := PrivateHelper.checkA (good t l) c d n
  refine includeGroup (P:=[(h,cluster t gs l h),(j,cluster t gs l j)]) (h:=j)
    m (PrivateHelper.singleton (PrivateHelper.marksA m i u ne r)) ?_ (haveList c) ?_
  · simp [i,u]
  exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_,c,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨d,Bool.and_eq_true_iff.mpr ⟨decide_eq_true n,r⟩⟩,rfl⟩⟩))

theorem pickB (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (i : h ∈ neighbors t gs l) (u : j ∈ neighbors t gs l) (v : k ∈ neighbors t gs l)
    (nd : [h,j,k].Nodup)
    (a : rCount t gs h = 2) (b : rCount t gs j = 2) (c : rCount t gs k = 2) :
    Included t gs l := by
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
  have r := PrivateHelper.checkB (good t l) d e g n n3 nz
  have read {x : Mask} (d : directs t x (cluster t gs l h) (cluster t gs l j)
      (cluster t gs l k)) : Detect t gs l (stamp t x) := by
    apply PrivateHelper.singleton
    simp only [directs,routeAny,Bool.or_eq_true] at d
    rcases d with (r|r)|r
    · exact PrivateHelper.marksB m i u v hj c r
    · exact PrivateHelper.marksB m i v u hk b r
    exact PrivateHelper.marksB m u v i jk a r
  obtain ⟨x,xm,xr⟩ : ∃ x ∈ [h,j,k], directs t x (cluster t gs l h) (cluster t gs l j)
      (cluster t gs l k) = true := by
    rcases r with (r|r)|r
    · exact ⟨h,by simp,r⟩
    · exact ⟨j,by simp,r⟩
    exact ⟨k,by simp,r⟩
  refine includeGroup (P:=[(h,cluster t gs l h),(j,cluster t gs l j),(k,cluster t gs l k)]) (h:=x)
    m (read xr) ?_ (haveList d) ?_
  · simp [i,u,v]
  apply List.mem_append.mpr
  right
  refine List.mem_flatMap.mpr ⟨_,d,List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨e,decide_eq_true n⟩,
    List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨g,?_⟩,List.mem_map.mpr
    ⟨x,List.mem_filter.mpr ⟨xm,xr⟩,rfl⟩⟩⟩⟩
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true n3,?_⟩
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun h => nz (List.isEmpty_iff.mp h))

theorem atlasComplete (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (sat : localZ t gs l = 3) : Included t gs l := by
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
      (valH : total t gs H (fun r _ => extraR r) = 3) : Included t gs l := by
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
      · exact pickA wf fr m mx my ne j (by omega)
      exact pickA wf fr m my mx (Ne.symm ne) (by omega) (by omega)
    | [x,y,z] =>
      have r := lim x (by simp)
      have q := lim y (by simp)
      have p := lim z (by simp)
      rw [total_cons,total_cons,total_cons,zero] at valH
      unfold extraR at valH
      exact pickB wf fr m (s (by simp : x ∈ [x,y,z])) (s (by simp : y ∈ [x,y,z]))
        (s (by simp : z ∈ [x,y,z])) nd (by omega) (by omega) (by omega)
    | _::_::_::_::_ => simp only [List.length_cons] at len;omega
  exact f _ (List.Subset.refl _) n sat

end
#print axioms MC.Lane.atlasComplete
end MC.Lane
