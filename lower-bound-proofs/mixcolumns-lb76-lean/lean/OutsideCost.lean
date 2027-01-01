import PressureFour
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 3000000
attribute [local irreducible] bill colors Mark.unary Mark.make heavy
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {h : Mask} {Q : Word}

/- The floor suffices for the triangle estimate. No upper degree,
gate count or restriction on the number of two-helper gates is needed. -/
theorem exceptFloor (fr : Fresh gs) (m : h ∈ helpers t gs)
    (s : ∀ x ∈ helpers t gs, 3 ≤ degree t gs x) (z : rCount t gs h = 0) :
    ∃ L : Word, sums (bills t gs) ⊆ sums L ∧
      (L.length : Int) + uCount t gs h = (bills t gs).length + stat t gs dark + 1 ∧
      ∀ x ∈ helpers t gs, x ≠ h → Covers t gs L x := by
  let H := helpers t gs
  have d : H.Nodup := (ndOdd fr).filter _
  obtain ⟨L,k,n,c⟩ := others (t:=t) (gs:=gs) ((d.erase h))
    (fun x i => s _ (List.mem_of_mem_erase i))
  refine ⟨L,k,?_,?_⟩
  · have p := List.perm_cons_erase m
    have w : stat t gs dark = total t gs (h::H.erase h) dark :=
      permInt (p.map (fun x => dark (rCount t gs x) (uCount t gs x)))
    rw [w,total_cons,dark,if_pos z];omega
  intro x i ne
  by_cases r : rCount t gs x = 0
  · exact c x ((List.mem_erase_of_ne ne).mpr i) r
  exact anchored (List.mem_filter.mpr ⟨i,decide_eq_true (Nat.pos_of_ne_zero r)⟩) k

theorem splitFloor (ok : Run t gs) (fr : Fresh gs) (m : h ∈ helpers t gs)
    (s : ∀ x ∈ helpers t gs, 3 ≤ degree t gs x) (z : rCount t gs h = 0) :
    ∃ L, Split t gs h L := by
  obtain ⟨L,k,n,p⟩ := exceptFloor fr m s z
  refine ⟨L,?_,fun x mx out _ i => triangle i mx out p⟩
  intro c
  let f := fun e => (sums L).contains (c ^^^ request t gs h e)
  let V := (missLinks t gs h).filter fun e => !f e
  let K := V.map fun e => c ^^^ request t gs h e
  have save := size (t:=t) (L:=L ++ K) ok (fun _ i => appL L K (k i)) (by
    intro j mj _
    by_cases r : j = h
    · subst j
      refine ⟨c,?_⟩
      intro e me
      by_cases b : f e = true
      · exact appL L K (List.contains_iff_mem.mp b)
      have v : e ∈ V := List.mem_filter.mpr ⟨me,by simp [b]⟩
      exact appR L K (memberSum (List.mem_map.mpr ⟨e,v,rfl⟩))
    exact (p j mj r).more (appL L K))
  have l : (classOf t gs h L c).length + K.length = uCount t gs h := by
    rw [show K.length = V.length from List.length_map _]
    exact Five.splitLength (missLinks t gs h) f
  rw [List.length_append] at save
  unfold slack;omega

theorem outsideClique (wf : wellFormed gs) (fr : Fresh gs) (s : ∀ x ∈ helpers t gs, degree t gs x ≤ 4)
    (sub : Q ⊆ absent t gs) (d : Q.Nodup) (six : 5 ≤ Q.length) :
    2*(Q.length-4) ≤ (holes t gs Q).length := by
  have no : ¬ Five.Clique t gs Q := by
    intro k
    obtain ⟨h,m,p⟩ := Five.five_block wf fr sub d k (by omega)
    have l : Q ⊆ missLinks t gs h := fun _ i => linkMem.mpr ⟨sub i,p _ i⟩
    have := subLen d l
    have := s _ m
    unfold degree uCount at this
    omega
  obtain ⟨L,n,i,u⟩ := Five.deficits wf fr sub d no
  exact Nat.le_trans u (subLen n (fun _ j => (holeMem d).mpr (i _ j)))

theorem allHeavy (ok : Run false gs) (fr : Fresh gs)
    (k : (bills false gs).length = 2*(pale gs).length) :
    ∀ x ∈ pale gs, item x ∈ heavy := by
  have aux (Q : Word) (sub : Q ⊆ absent false gs) :
      (Q.flatMap (bill false)).length =
        ((Q.filter (fun e => !decide (neighbors false gs e ≠ []))).map
          (fun e => (bill false e).length)).sum := by
    induction Q with
    | nil => rfl
    | cons x Q ih =>
      obtain ⟨i,j⟩ := List.cons_subset.mp sub
      rw [List.flatMap_cons,List.length_append,ih j,List.filter_cons]
      by_cases a : neighbors false gs x ≠ []
      · rw [(sixClaims ok.1 fr i).2 a];simp [a]
      simp [a]
  have sum : ((pale gs).map (fun e => (bill false e).length)).sum = 2*(pale gs).length :=
    (aux _ (List.Subset.refl _)).symm.trans k
  have tight (V : Word) :
      (V.map (fun e => (bill false e).length)).sum ≤ 2*V.length ∧
      ((V.map (fun e => (bill false e).length)).sum = 2*V.length →
        ∀ x ∈ V, (bill false x).length = 2) := by
    induction V with
    | nil => simp
    | cons y V ih =>
      have m : (bill false y).length ≤ 2 := capBill false y
      rw [List.map_cons,List.sum_cons,List.length_cons]
      refine ⟨by omega,?_⟩
      intro e x mx
      rcases List.mem_cons.mp mx with rfl|i
      · omega
      exact ih.2 (by omega) x i
  intro x m
  exact toHeavy ((tight (pale gs)).2 (by omega) x m)


end
#print axioms MC.Dense.splitFloor
end MC.Dense
