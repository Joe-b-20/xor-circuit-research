import LinkCost
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 2500000

def weight6 : Nat → Int
  | 3 => 1
  | 4 => 3
  | 5 | 6 => 4
  | _ => 0

noncomputable section
variable {t : Bool} {gs : List Gate} {H Q : Word}

def w6 (t : Bool) (gs : List Gate) (h : Mask) := weight6 (missLinks t gs h).length

theorem pack6 (wf : wellFormed gs) (fr : Fresh gs) (d : H.Nodup)
    (s : H ⊆ helpers t gs) (n : Q.Nodup) (c : Int) (lo : 0 ≤ c)
    (P : ∀ h ∈ H, 6*w6 t gs h ≤ c*((links t gs h Q).length*((links t gs h Q).length-1) : Nat)) :
    6*(H.map (w6 t gs)).sum ≤ c*(Q.length*(Q.length-1) : Nat) := by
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

theorem packingSix (wf : wellFormed gs) (fr : Fresh gs) (size : (absent t gs).length = 6) :
    ((helpers t gs).map (w6 t gs)).sum ≤ 4 := by
  let H := helpers t gs
  let Q := absent t gs
  have dh : H.Nodup := (ndOdd fr).filter _
  have dq : Q.Nodup := (evenND fr).filter _
  have sizeQ : Q.length = 6 := size
  have dl (i : Mask) : (missLinks t gs i).Nodup := dq.filter _
  have sl (i : Mask) : missLinks t gs i ⊆ Q := fun _ m => (linkMem.mp m).1
  by_cases has : ∃ i ∈ H, 4 ≤ (missLinks t gs i).length
  · obtain ⟨i,m,p⟩ := has
    let L := missLinks t gs i
    let R := Q.filter fun e => !L.contains e
    have nr : R.Nodup := dq.filter _
    have sz : R.length + L.length = 6 := (partitionCount dq (dl i) (sl i)).trans sizeQ
    have pp : 4 ≤ L.length := p
    have bound : ∀ j ∈ H.erase i, 6*w6 t gs j ≤ 3*((links t gs j R).length*((links t gs j R).length-1) : Nat) := by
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
      have ar : ∀ k ∈ List.range 4, ∀ v ∈ List.range 3, k ≤ v+1 →
          6*weight6 k ≤ 3*(v*(v-1) : Nat) := by decide +kernel
      exact ar A.length (List.mem_range.mpr (by omega)) B.length (List.mem_range.mpr (by omega)) led
    have charge := pack6 wf fr (dh.erase i) (fun _ u => List.mem_of_mem_erase u) nr 3 (by decide) bound
    have ar : ∀ k ∈ List.range 7, ∀ v ∈ List.range 3, k+v = 6 →
        6*weight6 k + 3*(v*(v-1) : Nat) ≤ 6*4 := by decide +kernel
    have key := ar L.length (List.mem_range.mpr (by omega)) R.length (List.mem_range.mpr (by omega)) (by omega)
    have eq : (H.map (w6 t gs)).sum = weight6 L.length + ((H.erase i).map (w6 t gs)).sum := by
      have same {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
        induction p with
        | nil => rfl
        | cons _ _ ih => simp [ih]
        | swap => simp only [List.sum_cons,Int.add_left_comm]
        | trans _ _ ih jh => exact ih.trans jh
      exact same ((List.perm_cons_erase m).map (w6 t gs))
    change (H.map _).sum ≤ 4
    omega
  have cap := Five.packing wf fr t
  have inc (V : Word) (sub : V ⊆ H) :
      6*(V.map (w6 t gs)).sum ≤ Five.bill t gs V := by
    induction V with
    | nil => simp [Five.bill,total]
    | cons i V ih =>
      obtain ⟨mi,k⟩ := List.cons_subset.mp sub
      specialize ih k
      have l : (missLinks t gs i).length < 4 := Nat.lt_of_not_ge fun h => has ⟨i,mi,h⟩
      have ar : ∀ k ∈ List.range 4, 6*weight6 k ≤ Five.price 6 k := by decide +kernel
      have z := ar _ (List.mem_range.mpr l)
      simp only [Five.bill,total_cons,List.map_cons,List.sum_cons,w6,uCount,size] at ih ⊢
      omega
  have v := inc H (List.Subset.refl _)
  rw [size] at cap
  have h : Five.limit 6 = 26 := by decide
  rw [h] at cap
  unfold H at v
  omega
end
#print axioms MC.Lane.packingSix
end MC.Lane
