import Incidences
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000

def weight7 : Nat → Int
  | 3 => 4
  | 4 => 13
  | 5 => 20
  | 6 => 25
  | 7 => 28
  | _ => 0

noncomputable section
variable {t : Bool} {gs : List Gate} {H Q : Word}

def packOn (t : Bool) (gs : List Gate) (H Q : Word) :=
  H.flatMap fun h => ordered (links t gs h Q) (links t gs h Q)

theorem packOnSize (wf : wellFormed gs) (fr : Fresh gs) (d : H.Nodup)
    (s : H ⊆ helpers t gs) (n : Q.Nodup) :
    (packOn t gs H Q).length ≤ Q.length * (Q.length-1) := by
  have dl (h : Mask) : (links t gs h Q).Nodup := n.filter _
  have nd : (packOn t gs H Q).Nodup := by
    induction H with
    | nil => simp [packOn]
    | cons h H ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp d
      obtain ⟨m,u⟩ := List.cons_subset.mp s
      simp only [packOn,List.flatMap_cons]
      refine List.nodup_append.mpr ⟨orderND (dl h) (dl h),ih b u,?_⟩
      intro e i g j r
      subst g
      obtain ⟨x,y,z⟩ := List.mem_flatMap.mp j
      obtain ⟨l,o,k⟩ := (orderMem (dl h)).mp i
      obtain ⟨l',o',_⟩ := (orderMem (dl x)).mp z
      obtain ⟨hb,oh⟩ := helperOk m
      have hj : h ≠ x := fun w => a (w.symm ▸ y)
      exact k (oneCommon wf fr hb (helperOk (u y)).1 hj oh
        (linkMem.mp o).2 (linkMem.mp l).2 (linkMem.mp o').2 (linkMem.mp l').2)
  rw [← orderSize]
  apply subLen nd
  intro e m
  obtain ⟨x,_,z⟩ := List.mem_flatMap.mp m
  obtain ⟨i,j,k⟩ := (orderMem (dl x)).mp z
  exact (orderMem n).mpr ⟨(linkMem.mp i).1,(linkMem.mp j).1,k⟩

def w7 (t : Bool) (gs : List Gate) (h : Mask) := weight7 (missLinks t gs h).length

theorem packBill (wf : wellFormed gs) (fr : Fresh gs) (d : H.Nodup)
    (s : H ⊆ helpers t gs) (n : Q.Nodup) (c : Int) (lo : 0 ≤ c)
    (P : ∀ h ∈ H, 6*w7 t gs h ≤ c*((links t gs h Q).length*((links t gs h Q).length-1) : Nat)) :
    6*(H.map (w7 t gs)).sum ≤ c*(Q.length*(Q.length-1) : Nat) := by
  refine Int.le_trans (b := c*((packOn t gs H Q).length : Int)) ?_
    (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (packOnSize wf fr d s n)) lo)
  clear d s
  induction H with
  | nil => simp [packOn]
  | cons h H ih =>
    have a := P h List.mem_cons_self
    have b := ih (fun x m => P x (List.mem_cons_of_mem _ m))
    simp only [packOn,List.flatMap_cons,List.length_append,orderSize,
      List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add] at b ⊢
    omega

theorem partitionCount {L : Word} (n : Q.Nodup) (d : L.Nodup) (s : L ⊆ Q) :
    (Q.filter fun x => !L.contains x).length + L.length = Q.length := by
  let P := Q.filter fun x => L.contains x
  have a : P.length ≤ L.length := subLen (n.filter _) (fun _ i => List.contains_iff_mem.mp (List.mem_filter.mp i).2)
  have b : L.length ≤ P.length := subLen d fun _ i => List.mem_filter.mpr ⟨s i,List.contains_iff_mem.mpr i⟩
  have parts (A : Word) : (A.filter (fun x => L.contains x)).length +
      (A.filter (fun x => !L.contains x)).length = A.length := by
    induction A with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases L.contains x <;> simp only [Bool.not_true,Bool.not_false, Bool.false_eq_true,
        if_false,if_true,List.length_cons] <;> omega
  have z : P.length + _ = Q.length := parts Q
  omega

theorem packingSeven (wf : wellFormed gs) (fr : Fresh gs) (size : (absent t gs).length = 7) :
    ((helpers t gs).map (w7 t gs)).sum ≤ 28 := by
  let H := helpers t gs
  let Q := absent t gs
  have dh : H.Nodup := (ndOdd fr).filter _
  have dq : Q.Nodup := (evenND fr).filter _
  have sizeQ : Q.length = 7 := size
  have dl (i : Mask) : (missLinks t gs i).Nodup := dq.filter _
  have sl (i : Mask) : missLinks t gs i ⊆ Q := fun _ m => (linkMem.mp m).1
  by_cases has : ∃ i ∈ H, 4 ≤ (missLinks t gs i).length
  · obtain ⟨i,m,p⟩ := has
    let L := missLinks t gs i
    let R := Q.filter fun e => !L.contains e
    have nr : R.Nodup := dq.filter _
    have sz : R.length + L.length = 7 := (partitionCount dq (dl i) (sl i)).trans sizeQ
    have pp : 4 ≤ L.length := p
    have bound : ∀ j ∈ H.erase i, 6*w7 t gs j ≤ 13*((links t gs j R).length*((links t gs j R).length-1) : Nat) := by
      intro j mj
      have ji : j ≠ i := fun eq => dh.not_mem_erase (eq ▸ mj : i ∈ H.erase i)
      let A := missLinks t gs j
      let B := links t gs j R
      have szB : B.length ≤ R.length := subLen (nr.filter _) fun _ r => (linkMem.mp r).1
      have led : A.length ≤ B.length+1 := by
        have other (x : Mask) (xa : x ∈ A) (xl : x ∉ L) : x ∈ B :=
          linkMem.mpr ⟨List.mem_filter.mpr ⟨sl _ xa,by simp [xl]⟩,(linkMem.mp xa).2⟩
        by_cases pos : ∃ x ∈ A, x ∈ L
        · obtain ⟨x,xa,xl⟩ := pos
          rw [← List.length_cons (a:=x)]
          apply subLen (dl j)
          intro y ya
          by_cases yl : y ∈ L
          · obtain ⟨hb,oh⟩ := helperOk (t:=t) (gs:=gs) (List.mem_of_mem_erase mj)
            exact List.mem_cons.mpr (.inl (oneCommon wf fr hb (helperOk m).1 ji oh
              (linkMem.mp ya).2 (linkMem.mp xa).2 (linkMem.mp yl).2 (linkMem.mp xl).2))
          exact List.mem_cons_of_mem _ (other _ ya yl)
        have := subLen (ys:=B) (dl j) fun x o => other x o fun u => pos ⟨x,o,u⟩
        exact Nat.le_succ_of_le this
      have ar : ∀ k ∈ List.range 5, ∀ v ∈ List.range 4, k ≤ v+1 →
          6*weight7 k ≤ 13*(v*(v-1) : Nat) := by decide +kernel
      exact ar A.length (List.mem_range.mpr (by omega)) B.length (List.mem_range.mpr (by omega)) led
    have charge := packBill wf fr (dh.erase i) (fun _ u => List.mem_of_mem_erase u) nr 13 (by decide) bound
    have ar : ∀ k ∈ List.range 8, ∀ v ∈ List.range 4, k+v = 7 →
        6*weight7 k + 13*(v*(v-1) : Nat) ≤ 6*28 := by decide +kernel
    have key := ar L.length (List.mem_range.mpr (by omega)) R.length (List.mem_range.mpr (by omega)) (by omega)
    have eq : (H.map (w7 t gs)).sum = weight7 L.length + ((H.erase i).map (w7 t gs)).sum := by
      have same {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
        induction p with
        | nil => rfl
        | cons _ _ ih => simp [ih]
        | swap => simp only [List.sum_cons,Int.add_left_comm]
        | trans _ _ ih jh => exact ih.trans jh
      exact same ((List.perm_cons_erase m).map (w7 t gs))
    change (H.map _).sum ≤ 28
    omega
  have charge := packBill wf fr dh (t:=t) (gs:=gs) (fun _ m => m) dq 4 (by decide) (by
    intro i mi
    have l : (missLinks t gs i).length < 4 := Nat.lt_of_not_ge fun h => has ⟨i,mi,h⟩
    have ar : ∀ k ∈ List.range 4, 6*weight7 k ≤ 4*(k*(k-1) : Nat) := by decide +kernel
    exact ar _ (List.mem_range.mpr l))
  rw [sizeQ] at charge
  change (H.map _).sum ≤ 28
  omega

#print axioms MC.Reverse.packingSeven
end
end MC.Reverse
