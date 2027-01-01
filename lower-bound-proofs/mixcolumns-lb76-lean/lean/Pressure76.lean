import NextLedgers
namespace MC.Next
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 3700000
noncomputable section
variable {t : Bool} {gs F T : List Gate} {e a : Int} {H : Word}

theorem nine (wf : wellFormed gs) (fr : Fresh gs) (q : (absent t gs).length = 9)
    (sub : H ⊆ helpers t gs) :
    6*((allContacts t gs H).length : Int) ≤ 18*(H.length : Int) +
      2*total t gs H isFull + 2*total t gs H plain + Five.bill t gs H := by
  have localCost : ∀ r ∈ List.range 4, ∀ u ∈ List.range 10,
      6*((r+u : Nat) : Int) ≤ 18 + 2*isFull r u + 2*plain r u + Five.price 9 u := by
    decide +kernel
  induction H with
  | nil => simp [Five.bill,total,allContacts]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    have r : rCount t gs h ≤ 3 := (repLimit wf fr m).1
    have u : uCount t gs h ≤ (absent t gs).length := List.length_filter_le _ _
    have k := localCost (rCount t gs h) (List.mem_range.mpr (by omega)) (uCount t gs h)
      (List.mem_range.mpr (by omega))
    specialize ih s
    simp only [Five.bill,total_cons,allContacts,List.flatMap_cons,List.length_append,
      List.length_map,List.length_cons,q,rCount,uCount] at k ih ⊢
    omega

theorem exceptional (ok : Run false F) (fr : Fresh F) (n : F.length = 76)
    (v : score false F = 9 ∧ X F = 32 ∧ Y F = 0 ∧ (absent false F).length = 9)
    (r : overflowAt false F ≤ 1) : False := by
  obtain ⟨m,x,y,q⟩ := v
  have t := nine ok.1 fr q (List.Subset.refl _)
  have l := Lane.budget ok.1 fr r
  change ((Lane.loaded false F).length : Int) ≤ Lane.limitS false ∧
    stat false F isFull + 2*((Lane.loaded false F).length : Int) ≤ Lane.limitF false at l
  have i := (Lane.jointPrice ok fr).2
  have w := Five.packing ok.1 fr false
  rw [q] at w
  have u := helpCount ok fr
  have j := (labelCounts ok.1 fr false).2
  have k := minimumContacts ok fr
  have d := fullBudget ok.1 fr false
  have z := (labelCounts ok.1 fr false).1
  simp only [stat,needBits,Lane.limitF,Lane.limitS,Bool.false_eq_true,if_false] at *
  rw [show Five.limit 9 = 62 by decide] at w
  omega

theorem pressure (h : Stable F T e a) (n : F.length = 76) :
    overflowAt false F + overflowAt true T ≤ 5 := by
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have f : 5 ≤ score false F := scoreBound h.forward ff
  have t : 6 ≤ score true T := scoreBound h.dual ft
  have i := h.fCap
  have j := h.tCap
  obtain ⟨u,v⟩ := Matching.exactPay h
  have p := h.fOdd
  have k := h.tOdd
  apply Classical.byContradiction
  intro high
  have joint : score false F + score true T ≤ 15 := by omega
  have front : score false F + 23 ≤ X F →
      score false F = 9 ∧ X F = 32 ∧ Y F = 0 ∧ (absent false F).length = 9 :=
    fun r => large h.forward ff n (show score false F ≤ 9 by omega) r
  have back : score true T + 23 ≤ X T →
      X T = score true T + 23 ∧ (score true T = 6 → Y T ≤ 4) :=
    fun r => large h.dual ft (h.sameLength.trans n) (show score true T ≤ 10 by omega) r
  have aF : score false F + 23 ≤ X F := by omega
  have z := front aF
  apply exceptional h.forward ff n z
  omega

theorem counterexample (hc : Computes gs) (n : gs.length ≤ 76) :
    ∃ F T e a, Stable F T e a ∧ F.length = 76 ∧ overflowAt false F + overflowAt true T ≤ 5 ∧
      3 ≤ Y T + HH true T + stat true T Dense.budget ∧
      (Matching.singles false F).length + (Matching.singles true T).length = 64 := by
  obtain ⟨F,T,e,a,h,lo,hi,b,_,_,p,_⟩ := Dense.below88 hc (by omega)
  have k : F.length = 76 := by omega
  exact ⟨F,T,e,a,h,k,pressure h k,p,b⟩
end
#print axioms MC.Next.pressure
#print axioms MC.Next.counterexample
end MC.Next
