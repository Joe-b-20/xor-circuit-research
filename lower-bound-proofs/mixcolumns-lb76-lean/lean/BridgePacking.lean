import BridgeDistance
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 6400000
set_option maxRecDepth 6000
variable {gs : List Gate} {Q H : Word}

/-- Restrict the ordered pair count to an arbitrary sublist of labels. -/
theorem occupied (wf : wellFormed gs) (fr : Fresh gs) (n : Q.Nodup) :
    (packOn true gs (helpers true gs) Q).length + (holes true gs Q).length ≤
      Q.length*(Q.length-1) := by
  have occ {p} (m : p ∈ packOn true gs (helpers true gs) Q) :
      p ∈ ordered Q Q ∧ Five.Link true gs p.1 p.2 := by
    obtain ⟨h,j,k⟩ := List.mem_flatMap.mp m
    obtain ⟨a,c,d⟩ := (orderMem (show (links true gs h Q).Nodup from n.filter _)).mp k
    obtain ⟨x,e⟩ := linkMem.mp a
    obtain ⟨y,f⟩ := linkMem.mp c
    exact ⟨(orderMem n).mpr ⟨x,y,d⟩,h,j,e,f⟩
  have aux {H : Word} (d : H.Nodup) (s : H ⊆ helpers true gs) : (packOn true gs H Q).Nodup := by
    have dl (h : Mask) : (links true gs h Q).Nodup := n.filter _
    have nd : (packOn true gs H Q).Nodup := by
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
    exact nd
  have nd := aux ((ndOdd fr).filter _) (List.Subset.refl _)
  rw [← List.length_append,← orderSize]
  refine subLen (List.nodup_append.mpr ⟨nd,(orderND n n).filter _,?_⟩) ?_
  · intro p m q j e
    subst q;exact ((holeMem n).mp j).2.2.2 (occ m).2
  intro p m
  exact (List.mem_append.mp m).elim (fun i => (occ i).1) (fun j => (List.mem_filter.mp j).1)

theorem pricing : ∀ r ∈ List.range 4, ∀ k ∈ List.range 10, ∀ f ∈ List.range 4,
    (0 < r → f = 0) →
    let u := k+f
    4*((r:Int)+u) ≤ 10 + 2*isFull r u + 2*weightedU r u + pairCost k + 2*pairCost f ∧
    6*((r:Int)+u) + 2*PrivateHelper.eligible r u ≤ 18 + 3*weightedU r u + pairCost k + 3*pairCost f ∧
    isFull r u + PrivateHelper.eligible r u + emptyRow r u ≤ 1 ∧
    (r = 0 → u ≤ 1 →
      4*((r:Int)+u)+6 ≤ 10 + 2*isFull r u + 2*weightedU r u + pairCost k + 2*pairCost f) ∧
    (6 ≤ k → 4*((r:Int)+u)+12 ≤ 10 + 2*isFull r u + 2*weightedU r u + pairCost k + 2*pairCost f) ∧
    (r = 0 → u = 2 → k ≤ 1 →
      4*((r:Int)+u)+6-4*(k:Int) ≤ 10 + 2*isFull r u + 2*weightedU r u + pairCost k + 2*pairCost f ∧
      6*((r:Int)+u)+2*PrivateHelper.eligible r u+6 ≤ 18 + 3*weightedU r u + pairCost k + 3*pairCost f) := by decide +kernel

theorem separateRows (wf : wellFormed gs) (fr : Fresh gs)
    (l : (absent true gs).length ≤ 9) (d : (far gs).length ≤ 3)
    (s : H ⊆ helpers true gs) :
    let N := ((allContacts true gs H).length:Int)
    let F := total true gs H isFull
    let Z := total true gs H weightedU
    let O := total true gs H PrivateHelper.eligible
    let K := ((packOn true gs H (close gs)).length:Int)
    let R := ((packOn true gs H (far gs)).length:Int)
    4*N ≤ 10*(H.length:Int) + 2*F + 2*Z + K + 2*R ∧
    6*N + 2*O ≤ 18*(H.length:Int) + 3*Z + K + 3*R ∧
    F + O + total true gs H emptyRow ≤ H.length ∧
    (∀ h ∈ H, rCount true gs h = 0 → uCount true gs h ≤ 1 →
      4*N+6 ≤ 10*(H.length:Int) + 2*F + 2*Z + K + 2*R) ∧
    (∀ h ∈ H, 6 ≤ (patch gs h).length →
      4*N+12 ≤ 10*(H.length:Int) + 2*F + 2*Z + K + 2*R) ∧
    (∀ h ∈ H, rCount true gs h = 0 → uCount true gs h = 2 → (patch gs h).length ≤ 1 →
      4*N+6-4*((patch gs h).length:Int) ≤ 10*(H.length:Int) + 2*F + 2*Z + K + 2*R ∧
      6*N+2*O+6 ≤ 18*(H.length:Int) + 3*Z + K + 3*R) := by
  induction H with
  | nil =>
    simp only [total,allContacts,packOn,List.flatMap_nil,List.map_nil,List.sum_nil,List.length_nil,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  | cons h H ih =>
    obtain ⟨m,sub⟩ := List.cons_subset.mp s
    specialize ih sub
    have u : rCount true gs h ≤ 3 := (repLimit wf fr m).1
    have k : (patch gs h).length ≤ (close gs).length := List.length_filter_le _ _
    have f : (longAt gs h).length ≤ (far gs).length := List.length_filter_le _ _
    have w := partition gs
    have v := splitPatch gs h
    have p := pricing (rCount true gs h) (List.mem_range.mpr (by omega))
      (patch gs h).length (List.mem_range.mpr (by omega))
      (longAt gs h).length (List.mem_range.mpr (by omega)) (by
        intro a
        have e : uCount true gs h ≤ (patch gs h).length := (relation h).2 a
        omega)
    rw [v] at p
    simp only [patch,longAt,pairCost,rCount,uCount] at p
    simp only [allContacts,packOn,total_cons,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,orderSize,rCount,uCount,patch] at ih ⊢
    refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
    · intro x i a b
      rcases List.mem_cons.mp i with rfl | i
      · have := p.2.2.2.1 a b;omega
      have := ih.2.2.2.1 x i a b;omega
    · intro x i a
      rcases List.mem_cons.mp i with rfl | i
      · have := p.2.2.2.2.1 a;omega
      have := ih.2.2.2.2.1 x i a;omega
    intro x i a b c
    rcases List.mem_cons.mp i with rfl | i
    · have := p.2.2.2.2.2 a b c
      omega
    have := ih.2.2.2.2.2 x i a b c
    omega
end
#print axioms MC.Bridge.separateRows
end MC.Bridge
