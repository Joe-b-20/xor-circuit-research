import Deficit
import Moments

namespace MC.Five
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 1800000
attribute [local irreducible] core

def reserve (q : Nat) : Int := 2*((q-4 : Nat) : Int)
def price (q u : Nat) : Int := pairCost u - if u=q then reserve q else 0
def limit (q : Nat) : Int := pairCost q - reserve q

noncomputable section
variable {t : Bool} {gs : List Gate}

theorem usedND (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (usedPairs t gs (helpers t gs)).Nodup := by
  have dq : (absent t gs).Nodup := (evenND fr).filter _
  have dl (h : Mask) : (missLinks t gs h).Nodup := dq.filter _
  suffices ∀ H : Word, H.Nodup → H ⊆ helpers t gs → (usedPairs t gs H).Nodup from
    this _ ((ndOdd fr).filter _) (List.Subset.refl _)
  intro H d s
  induction H with
  | nil => simp [usedPairs]
  | cons h H ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    obtain ⟨m,u⟩ := List.cons_subset.mp s
    simp only [usedPairs,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨orderND (dl h) (dl h),ih b u,?_⟩
    intro e i g j r
    subst g
    obtain ⟨x,y,z⟩ := List.mem_flatMap.mp j
    obtain ⟨l,o,n⟩ := (orderMem (dl h)).mp i
    obtain ⟨l',o',_⟩ := (orderMem (dl x)).mp z
    obtain ⟨hb,oh⟩ := helperOk m
    have hj : h ≠ x := fun w => a (w.symm ▸ y)
    exact n (oneCommon wf fr hb (helperOk (u y)).1 hj oh
      (linkMem.mp o).2 (linkMem.mp l).2 (linkMem.mp o').2 (linkMem.mp l').2)

theorem noncomplete (wf : wellFormed gs) (fr : Fresh gs) (no : ¬ Clique t gs (absent t gs)) :
    ((usedPairs t gs (helpers t gs)).length : Int) ≤ limit (absent t gs).length := by
  have dq : (absent t gs).Nodup := (evenND fr).filter _
  have dl (h : Mask) : (missLinks t gs h).Nodup := dq.filter _
  have info {p : Mask × Mask} (m : p ∈ usedPairs t gs (helpers t gs)) :
      p ∈ ordered (absent t gs) (absent t gs) ∧ Link t gs p.1 p.2 := by
    obtain ⟨h,mh,i⟩ := List.mem_flatMap.mp m
    obtain ⟨a,b,c⟩ := (orderMem (dl h)).mp i
    obtain ⟨ma,x⟩ := linkMem.mp a
    obtain ⟨mb,y⟩ := linkMem.mp b
    exact ⟨(orderMem dq).mpr ⟨ma,mb,c⟩,h,mh,x,y⟩
  obtain ⟨L,d,l,e⟩ := deficits wf fr (List.Subset.refl _) dq no
  have n : (L ++ usedPairs t gs (helpers t gs)).Nodup := by
    refine List.nodup_append.mpr ⟨d,usedND wf fr t,?_⟩
    intro p i q j eq
    subst q
    exact (l p i).2.2.2 (info j).2
  have sub : L ++ usedPairs t gs (helpers t gs) ⊆ ordered (absent t gs) (absent t gs) := by
    intro p i
    rcases List.mem_append.mp i with i|i
    · obtain ⟨x,y,z,_⟩ := l p i
      exact (orderMem dq).mpr ⟨x,y,Ne.symm z⟩
    exact (info i).1
  have b := subLen n sub
  rw [List.length_append,orderSize] at b
  unfold limit reserve pairCost
  omega

def bill (t : Bool) (gs : List Gate) (H : Word) :=
  total t gs H (fun _ u => price (absent t gs).length u)

theorem rebates (t : Bool) (gs : List Gate) (H : Word) :
    bill t gs H ≤ (usedPairs t gs H).length ∧
    ((∃ h ∈ H, uCount t gs h = (absent t gs).length) →
      bill t gs H + reserve (absent t gs).length ≤ (usedPairs t gs H).length) := by
  induction H with
  | nil => simp [bill,total,usedPairs]
  | cons h H ih =>
    have c : bill t gs (h::H) = price (absent t gs).length (uCount t gs h) + bill t gs H :=
      total_cons _ _ _ _ _
    have p : ((usedPairs t gs (h::H)).length : Int) =
        pairCost (uCount t gs h) + (usedPairs t gs H).length := by
      simp only [usedPairs,List.flatMap_cons,List.length_append,orderSize,Int.natCast_add,
        pairCost,uCount]
    rw [c,p]
    unfold price
    split
    · have nn : 0 ≤ reserve (absent t gs).length := by unfold reserve;omega
      omega
    refine ⟨by omega,?_⟩
    rintro ⟨x,m,i⟩
    rcases List.mem_cons.mp m with rfl|m
    · contradiction
    have := ih.2 ⟨x,m,i⟩;omega

theorem packing (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    bill t gs (helpers t gs) ≤ limit (absent t gs).length := by
  have dq : (absent t gs).Nodup := (evenND fr).filter _
  obtain ⟨p,q⟩ := rebates t gs (helpers t gs)
  by_cases s : Clique t gs (absent t gs)
  · have b := (packLabels wf fr t).2
    by_cases big : 5 ≤ (absent t gs).length
    · obtain ⟨h,m,a⟩ := five_block wf fr (List.Subset.refl _) dq s big
      have r : uCount t gs h = (absent t gs).length := by
        refine Nat.le_antisymm (List.length_filter_le _ _) (subLen dq ?_)
        exact fun x i => linkMem.mpr ⟨i,a x i⟩
      have := q ⟨h,m,r⟩
      unfold limit pairCost;omega
    unfold limit reserve pairCost;omega
  exact Int.le_trans p (noncomplete wf fr s)
end
#print axioms MC.Five.packing
end MC.Five
