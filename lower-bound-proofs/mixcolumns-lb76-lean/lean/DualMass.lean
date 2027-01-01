import DualArms
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4400000
set_option maxRecDepth 6000
variable {t : Bool} {F T : List Gate} {U V : Word} {e a : Int} {x : Mask}

/-- Boundary vertices contribute their degree minus one. All other
vertices contribute their degree minus two. -/
def weight (t : Bool) (G : List Gate) (x : Mask) :=
  degreeAt G x - (if x ∈ core t then 1 else 2)
def mass (t : Bool) (G : List Gate) (D : Test) :=
  (((wires G).filter D).map (weight t G)).sum

structure Duality (t : Bool) (F T : List Gate) (U : Word) : Prop where
  ok : Run t F
  dual : Run (!t) T
  fr : Fresh F
  back : Fresh T
  use : NoLeaf (!t) T
  recd : Record F (originKey t) U
  balance : ∀ x, (rows (!t)).count x + (uses T).count x =
    inputs.count x + (T.map val).count x + U.count x

theorem paired (p : Stable F T e a) :
    ∃ U V, Duality false F T U ∧ Duality true T F V := by
  obtain ⟨U,V,k,_⟩ := p.history
  have f := freshLeast p.forward p.minimum
  have b := freshLeast p.dual (p.sameLength.symm ▸ p.minimum)
  have r := k.back
  rw [switchKey] at r
  exact ⟨U,V,⟨p.forward,p.dual,f,b,p.backUse,k.front,fun x => (traceCount k x).2⟩,
    ⟨p.dual,p.forward,b,f,p.frontUse,r,fun x => (traceCount k x).1⟩⟩

theorem Duality.inside (p : Duality t F T U) : U ⊆ wires T := by
  intro x m
  have i := List.count_pos_iff.mpr m
  have c := p.balance x
  by_cases k : x ∈ rows (!t)
  · exact p.dual.2 (List.mem_append.mpr (.inr k))
  rw [List.count_eq_zero_of_not_mem k] at c
  exact usedWire p.dual.1 (List.count_pos_iff.mp (by omega))

theorem Duality.count (p : Duality t F T U) (x : Mask) :
    U.count x = weight (!t) T x := by
  have c := p.balance x
  unfold weight
  by_cases m : x ∈ core (!t)
  · rw [if_pos m,Matching.atBoundary p.dual p.back m c];omega
  rw [if_neg m,Matching.byRole]
  have out : x ∉ inputs := fun i => m (List.mem_append.mpr (.inl i))
  have notR : x ∉ rows (!t) := fun i => m (List.mem_append.mpr (.inr i))
  rw [List.count_eq_zero_of_not_mem out,List.count_eq_zero_of_not_mem notR] at c
  have d := (wiresND p.back).count (a:=x)
  rw [wires,List.count_append,List.count_eq_zero_of_not_mem out] at d
  by_cases i : x ∈ T.map val ++ inputs
  · rw [if_pos i] at d;omega
  rw [if_neg i] at d
  have miss : x ∉ U := fun n => i (p.inside n)
  rw [List.count_eq_zero_of_not_mem miss] at c ⊢;omega

theorem tally {W : Word} (nd : W.Nodup) (sub : U ⊆ W) (D : Test) :
    ((W.filter D).map U.count).sum = (U.filter D).length := by
  induction U with
  | nil => simp;induction W.filter D <;> simp_all
  | cons x U ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    specialize ih s
    have plus (A : Word) :
        (A.map (x::U).count).sum = A.count x + (A.map U.count).sum := by
      induction A with
      | nil => simp
      | cons y A a =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,a]
        simp only [List.count_cons]
        by_cases n : x = y
        · subst y;simp;omega
        rw [beq_eq_false_iff_ne.mpr n,beq_eq_false_iff_ne.mpr (Ne.symm n)];simp;omega
    have z : (W.filter D).Nodup := nd.filter D
    rw [plus,ih,z.count,List.filter_cons]
    cases h : D x <;> simp [m,h,Nat.add_comm]

theorem Duality.bill (p : Duality t F T U) (D : Test) :
    mass (!t) T D = (U.filter D).length := by
  unfold mass
  have e : weight (!t) T = U.count := funext fun x => (p.count x).symm
  rw [e,tally (wiresND p.back) p.inside]

theorem Duality.used (p : Duality t F T U) (m : x ∈ helpers (!t) T) : x ∈ U := by
  have b := (helperOk m).1
  have h := p.use x (List.mem_filter.mp m).1 b
  have v : x ∈ T.map val := (List.mem_filter.mp (List.mem_filter.mp m).1).1
  have l := List.count_pos_iff.mpr v
  rw [← List.count_pos_iff,p.count,weight,if_neg b,Matching.byRole];omega

theorem cap (p : Duality t F T U) {D : Test} (v : D x = true) :
    weight (!t) T x ≤ mass (!t) T D := by
  rw [p.bill,← p.count]
  have eq : (U.filter D).count x = U.count x := by
    clear p
    induction U with
    | nil => rfl
    | cons y L ih =>
      rw [List.filter_cons]
      by_cases k : y = x
      · subst y
        rw [if_pos v,List.count_cons,List.count_cons,ih]
      rw [List.count_cons,beq_eq_false_iff_ne.mpr k]
      split
      · rw [List.count_cons,beq_eq_false_iff_ne.mpr k,ih]
      simp [ih]
  rw [← eq];exact List.count_le_length
#print axioms MC.Dual.paired
#print axioms MC.Dual.Duality.bill
end MC.Dual
