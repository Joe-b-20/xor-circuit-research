import JointRoute
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {F : List Gate} {tag : Gate → Mask}
def rest : List Nat := [1,2,3,4,5,6,7]
def otherCost (I : Word) := (rest.map fun i => bill i I).sum
def kept (F : List Gate) := (F.filter (fun g => (stage F).contains (val g))).length

theorem stageBudget (fr : Fresh F) : area (stage F) F + otherCost (stage F) ≤ kept F := by
  induction F with
  | nil => native_decide
  | cons g F ih =>
    have k := ih fr.2
    have n : val g ∉ stage F := fun m => fr.1 ((stageInfo fr.2).2.1 m)
    unfold kept area at *
    rw [stage]
    split
    next h =>
      obtain ⟨u,r⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v,l⟩ := Bool.and_eq_true_iff.mp u
      have t : otherCost (val g::stage F) ≤ (rest.map fun i => indicator i (val g)).sum +
          otherCost (stage F) :=
        sumTwo _ _ _ _ (fun i _ => tick (g:=g) (List.contains_iff_mem.mp l) (List.contains_iff_mem.mp r) i)
      have e := onlyOne (singleOK v)
      rw [weight,show positions = 0::rest by decide,List.map_cons,List.sum_cons,indicator] at e
      have o : ∀ j ∈ F, val j ≠ val g :=
        fun j m eq => fr.1 (eq ▸ tailVal (List.mem_map_of_mem m))
      have z : F.filter (fun j => (val g::stage F).contains (val j)) =
          F.filter (fun j => (stage F).contains (val j)) := by
        apply List.filter_congr;intro j m;simp [o j m]
      have y : F.filter (region (val g::stage F)) = F.filter (region (stage F)) := by
        apply List.filter_congr;intro j m;simp [region,o j m]
      rw [List.filter_cons,List.filter_cons,if_pos (List.contains_iff_mem.mpr List.mem_cons_self),z,
        List.length_cons,y]
      split
      next on =>
        have a := bne_iff_ne.mp (Bool.and_eq_true_iff.mp on).2
        have b : nib 0 (val g) ≠ 0 := by
          intro b
          have f := extract 0 (by decide) (val g) 0 (b.trans (nib0 0).symm)
          exact a (by simpa [low] using f)
        rw [if_neg b] at e
        rw [List.length_cons];omega
      split at e <;> omega
    have z : ¬region (stage F) g := by simp [region,n]
    rw [List.filter_cons,if_neg z,List.filter_cons,if_neg (by simpa using n)]
    exact k

theorem rawCharge (fr : Fresh F) :
    area (stage F) F ≤ unused F + feeAt (stage F) 0 := by
  have a := stageBudget fr
  have b := feesAt (stage F)
  have t : total (stage F) = bill 0 (stage F) + otherCost (stage F) := by
    rw [total,show positions = 0::rest by decide,List.map_cons,List.sum_cons];rfl
  have u : bill 0 (stage F) ≤ feeAt (stage F) 0 +
      (total (stage F) - (positions.map (feeAt (stage F))).sum) := by
    let I := stage F
    have v : (positions.map (feeAt I)).sum ≤ L Kind.diag (book 0 I) + otherCost I := by
      let g i := L (if dropHigh i then Kind.first else Kind.diag) (book i I)
      let h i := L (if freePos i then Kind.start else Kind.step) (book i I)
      have e : (positions.map (feeAt I)).sum = (positions.map fun i => g i + h i).sum := rotate g h
      rw [e,show positions = 0::rest by decide,List.map_cons,List.sum_cons]
      have s : g 0 + h 0 = L Kind.diag (book 0 I) := by
        rw [show h 0 = 0 from (budgets _).2.2.1,Nat.add_zero];rfl
      rw [s];apply Nat.add_le_add_left
      unfold otherCost
      generalize rest = M
      induction M with
      | nil => simp
      | cons i M ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
        apply Nat.add_le_add _ ih
        obtain ⟨_,_,c,_,_,_,d,e,_⟩ := budgets (book i I)
        unfold g h bill;split <;> split <;> omega
    have r : L Kind.diag (book 0 I) ≤ feeAt I 0 := Nat.le_add_right _ _
    unfold I at v r;omega
  unfold unused kept at *;omega

theorem siteBudget (p : Forward F (F.map tag)) (n : ¬Crosses F tag) :
    area (pool F) F ≤ area (stage F) F + volume F tag 0 + unusedGates F tag := by
  suffices ∀ G : List Gate, G ⊆ F → area (pool F) G ≤ area (stage F) G +
      (G.filter (live F tag 0)).length + (G.map (spare F tag)).sum from this F (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp [area]
  | cons g G ih =>
    intro q
    obtain ⟨m,u⟩ := List.cons_subset.mp q
    have a := ih u
    unfold area at *
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.map_cons,List.sum_cons]
    by_cases r : region (pool F) g
    · rw [if_pos r]
      by_cases d : val g ∈ stage F
      · have v : region (stage F) g := Bool.and_eq_true_iff.mpr
          ⟨List.contains_iff_mem.mpr d,(Bool.and_eq_true_iff.mp r).2⟩
        rw [if_pos v];split <;> simp only [List.length_cons] <;> omega
      by_cases l : live F tag 0 g
      · rw [if_pos l];split <;> simp only [List.length_cons] <;> omega
      have z : sites F tag g = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i h
        have y := uniqueSite p n m r h
        subst i;exact l (List.mem_filter.mp h).2
      have y : spare F tag g = 1 := by simp [spare,load,retained,d,z]
      rw [y,if_neg l];split <;> simp only [List.length_cons] <;> omega
    rw [if_neg r];split <;> split <;> simp only [List.length_cons] <;> omega

theorem jointCost (p : Forward F (F.map tag)) (n : ¬Crosses F tag) :
    1 ≤ unused F + unusedGates F tag + surplus F tag 0 + surplus F tag 1 := by
  by_cases t : surplus F tag 1 = 0
  · obtain ⟨_,b,c⟩ := poolFacts p.fr
    have i := counted p.ok.1 p.fr c b (goalsIn p n) (mustPay p t)
    have a := siteBudget p n
    have y := rawCharge p.fr
    rw [surplus,show billAt 0 = 14 by decide]
    omega
  omega
#print axioms MC.Cut.Strip.Joint.jointCost
end MC.Cut.Strip.Joint
