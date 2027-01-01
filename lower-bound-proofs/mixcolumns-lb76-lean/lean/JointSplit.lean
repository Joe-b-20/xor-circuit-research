import JointSharing
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {tag : Gate → Mask} {g : Gate} {x : Mask} {i j : Nat}
def used (I : Word) (i : Nat) (g : Gate) := I.contains (val g) && val g &&& stripe i != 0
def paid (F : List Gate) (i : Nat) := (F.filter (used (stage F) i)).length
def fee (I : Word) (i : Nat) :=
  L (if dropHigh i then Kind.first else Kind.diag) (book i I) +
  L (if freePos i then Kind.start else Kind.step) (book i I)
def margin (F : List Gate) (i : Nat) := paid F i - fee (stage F) i

theorem stepCount (r : Fresh (g::F)) (s : i ∈ positions) :
    paid (g::F) i = paid F i + (if keepGate (stage F) g then indicator i (val g) else 0) := by
  have a : val g ∉ stage F := fun m => r.1 ((stageInfo r.2).2.1 m)
  have h : ∀ j ∈ F, val j ≠ val g :=
    fun j m eq => r.1 (eq ▸ tailVal (List.mem_map_of_mem m))
  have b : F.filter (used (val g::stage F) i) = F.filter (used (stage F) i) := by
    apply List.filter_congr;intro j m;simp [used,h j m]
  have e : nib i (val g) = 0 ↔ val g &&& stripe i = 0 :=
    ⟨fun v => by simpa using extract i s (val g) 0 (v.trans (nib0 i).symm),vanish s⟩
  rw [paid,paid,stage];split
  · rw [List.filter_cons,b,indicator]
    by_cases u : nib i (val g) = 0
    · rw [if_neg (show ¬used (val g::stage F) i g by simp [used,e.mp u]),if_pos u,Nat.add_zero]
    have w : used (val g::stage F) i g := Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr List.mem_cons_self,bne_iff_ne.mpr (fun t => u (e.mpr t))⟩
    rw [if_pos w,List.length_cons,if_neg u]
  rw [List.filter_cons,if_neg (show ¬used (stage F) i g by simp [used,a]),Nat.add_zero]

theorem pricePaid (fr : Fresh F) (s : i ∈ positions) : fee (stage F) i ≤ paid F i := by
  have b : bill i (stage F) ≤ paid F i := by
    induction F with
    | nil =>
      have a : ∀ k ∈ positions, bill k (stage []) = 0 := by native_decide
      rw [a _ s];exact Nat.zero_le _
    | cons g F ih =>
      have q := ih fr.2
      rw [stepCount fr s,stage]
      split
      next a =>
        have c := Bool.and_eq_true_iff.mp a
        have v := tick (g:=g) (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp c.1).2)
          (List.contains_iff_mem.mp c.2) i
        omega
      exact q
  obtain ⟨_,_,c,_,_,_,d,e,_⟩ := budgets (book i (stage F))
  unfold fee;unfold bill at b
  split <;> split <;> omega

theorem paidSum (fr : Fresh F) : (positions.map (paid F)).sum ≤ kept F := by
  induction F with
  | nil => native_decide
  | cons g F ih =>
    have t := ih fr.2
    have a := sumTwo positions (paid (g::F)) (paid F)
      (fun i => if keepGate (stage F) g then indicator i (val g) else 0)
      (fun _ s => Nat.le_of_eq (stepCount fr s))
    unfold kept at *
    rw [stage];split
    next h =>
      have z : F.filter (fun j => (val g::stage F).contains (val j)) =
          F.filter (fun j => (stage F).contains (val j)) := by
        apply List.filter_congr;intro j m
        have o : val j ≠ val g := fun eq => fr.1 (eq ▸ tailVal (List.mem_map_of_mem m))
        simp [o]
      rw [List.filter_cons,if_pos (List.contains_iff_mem.mpr List.mem_cons_self),z,List.length_cons]
      have l := onlyOne (singleOK (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)
      unfold weight at l
      simp only [h,if_true] at a;omega
    next h =>
      have n : val g ∉ stage F := fun m => fr.1 ((stageInfo fr.2).2.1 m)
      rw [List.filter_cons,if_neg (by simpa using n)]
      simp only [if_neg h] at a
      rw [zeros (s:=positions.map fun _ => 0) (by
        intro z v;obtain ⟨_,_,rfl⟩ := List.mem_map.mp v;rfl)] at a
      omega

theorem margins (fr : Fresh F) : margin F 0 + margin F 3 ≤ unused F ∧
    area (stage F) F ≤ feeAt (stage F) 0 + margin F 0 ∧
    area3 F ≤ feeAt (stage F) 3 + margin F 3 := by
  have a : (positions.map (feeAt (stage F))).sum = (positions.map (fee (stage F))).sum :=
    rotate (fun i => L (if dropHigh i then Kind.first else Kind.diag) (book i (stage F)))
      (fun i => L (if freePos i then Kind.start else Kind.step) (book i (stage F)))
  have b : ∀ T : List Nat, T ⊆ positions → (T.map (margin F)).sum +
      (T.map (fee (stage F))).sum = (T.map (paid F)).sum := by
    intro T
    induction T with
    | nil => simp
    | cons i T ih =>
      intro v
      obtain ⟨s,u⟩ := List.cons_subset.mp v
      have q := pricePaid fr s;have l := ih u
      simp only [List.map_cons,List.sum_cons];rw [margin];omega
  have e := b positions (List.Subset.refl _)
  have v := paidSum fr
  have d : margin F 0 + margin F 3 ≤ (positions.map (margin F)).sum := by
    rw [show positions = [0,1,2,3,4,5,6,7] by decide]
    simp only [List.map_cons,List.sum_cons];omega
  refine ⟨?_,?_,?_⟩
  · unfold unused;rw [a];unfold kept at v;omega
  · have l : fee (stage F) 0 ≤ feeAt (stage F) 0 := by
      rw [fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero];exact Nat.le_add_right _ _
    change paid F 0 ≤ _
    unfold margin;omega
  have l : fee (stage F) 3 ≤ feeAt (stage F) 3 := by
    rw [fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero];exact Nat.le_add_right _ _
  change paid F 3 ≤ _
  unfold margin;omega
end MC.Cut.Strip.Joint
