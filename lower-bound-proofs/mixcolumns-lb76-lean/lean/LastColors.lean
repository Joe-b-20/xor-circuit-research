import LastBranch
import BillCatalogue
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 3000000
attribute [local irreducible] bill colors Mark.unary Mark.make heavy
noncomputable section
open Classical
variable {gs : List Gate} {a b c d : Mask} {U V : Word}

theorem tightND (nd : U.Nodup) (sub : U ⊆ V) (e : U.length = V.length) : V.Nodup := by
  induction U generalizing V with
  | nil => rw [List.eq_nil_of_length_eq_zero e.symm];simp
  | cons x U ih =>
    obtain ⟨i,j⟩ := List.cons_subset.mp sub
    obtain ⟨n,m⟩ := List.nodup_cons.mp nd
    have s : U ⊆ V.erase x := by
      intro y p
      exact (List.mem_erase_of_ne (show y ≠ x from fun q => n (q ▸ p))).mpr (j p)
    have k : U.length = (V.erase x).length := by rw [List.length_erase_of_mem i,← e];simp
    have w := ih m s k
    have z : x ∉ V.erase x := by
      intro f
      have r : x::U ⊆ V.erase x := List.cons_subset.mpr ⟨f,s⟩
      have := subLen (List.nodup_cons.mpr ⟨n,m⟩) r
      rw [List.length_cons] at this;omega
    exact (List.perm_cons_erase i).nodup_iff.mpr (List.nodup_cons.mpr ⟨z,w⟩)

theorem suffix (A B : Word) (m : (sums (A ++ B)).Nodup) : (sums B).Nodup := by
  induction A with
  | nil => exact m
  | cons x A ih =>
    rw [List.cons_append,Innovations.sums] at m
    exact ih (List.nodup_append.mp m).1

theorem independent (ok : Run false gs) (fr : Fresh gs)
    (br : Branch false gs) (s : Strict false gs)
    (ma : a ∈ absent false gs) (mb : b ∈ absent false gs) (ne : a ≠ b) :
    free (item a) (item b) = true := by
  obtain ⟨_,r,y,k,_⟩ := last ok fr br s
  obtain ⟨K,len,span⟩ := fund (L:=bills false gs) ok (List.Subset.refl _)
    (fun h m z => False.elim (r h m z))
  have nl := br.2.2.1
  have z : K = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [z,List.nil_append] at span
  let Q := absent false gs
  let R := (Q.erase a).erase b
  have p : Q.Perm (a::b::R) := (List.perm_cons_erase ma).trans (.cons _
    (List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr mb)))
  have u : (bills false gs).Perm (R.flatMap (bill false) ++ (bill false a ++ bill false b)) := by
    have w := p.flatMap_right (bill false)
    rw [List.flatMap_cons,List.flatMap_cons,← List.append_assoc] at w
    exact w.trans List.perm_append_comm
  have v := included (L:=bills false gs) (T:=R.flatMap (bill false) ++ (bill false a ++ bill false b))
    (fun _ i => memberSum (u.subset i))
  have f : (targets false).length = 8 ∧ (sums (targets false)).Nodup := independentColors false
  have nd := tightND f.2 (V:=sums (R.flatMap (bill false) ++ (bill false a ++ bill false b)))
    (fun _ m => v (span m)) (by rw [sumsize,sumsize,f.1,← u.length_eq,k])
  rw [free,decide_eq_true_eq]; exact suffix (R.flatMap (bill false)) (bill false a ++ bill false b) nd

def pale (gs : List Gate) :=
  (absent false gs).filter fun e => !decide (neighbors false gs e ≠ [])

theorem paleInfo (ok : Run false gs) (fr : Fresh gs)
    (br : Branch false gs) (s : Strict false gs) :
    (pale gs).Nodup ∧ (pale gs).length = 4 ∧ pale gs ⊆ absent false gs ∧
    ∀ x ∈ pale gs, item x ∈ heavy := by
  obtain ⟨_,_,_,k,l⟩ := last ok fr br s
  have len : busy false gs + (pale gs).length = (absent false gs).length :=
    Five.splitLength _ (fun e => decide (neighbors false gs e ≠ []))
  have q : (absent false gs).length = 8 := br.2.1
  have four : (pale gs).length = 4 := by omega
  have d : (absent false gs).Nodup := (evenND fr).filter _
  refine ⟨d.filter _,four,fun _ i => (List.mem_filter.mp i).1,?_⟩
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
  have sum : ((pale gs).map (fun e => (bill false e).length)).sum = 8 :=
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

theorem near {x y : Mask} (v : Five.Link false gs x y) :
    (Std.HashSet.ofList (pairs (core false))).contains (x ^^^ y) = true := by
  obtain ⟨_,_,⟨a,ma,_,_,p⟩,b,mb,_,_,q⟩ := v
  have u := eqn_xor p
  have w := eqn_xor q
  rw [show x ^^^ y = a ^^^ b by bv_decide]
  exact Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_ofList.mpr
    (List.contains_iff_mem.mpr (in_pairs ma mb)))

theorem sparse (ok : Run false gs) (fr : Fresh gs)
    (br : Branch false gs) (s : Strict false gs)
    (ma : a ∈ pale gs) (mb : b ∈ pale gs) (mc : c ∈ pale gs) (md : d ∈ pale gs)
    (nd : [a,b,c,d].Nodup) (ab : Five.Link false gs a b) :
    ¬ Five.Link false gs a c ∧ ¬ Five.Link false gs b c ∧ ¬ Five.Link false gs c d := by
  obtain ⟨_,_,sub,u⟩ := paleInfo ok fr br s
  have two {x y} (i : x ∈ pale gs) (j : y ∈ pale gs) (k : x ≠ y) :=
    independent ok fr br s (sub i) (sub j) k
  have j := List.all_eq_true.mp (List.all_eq_true.mp finite.2 _ (u _ ma)) _ (u _ mb)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    or_false,not_or,List.nodup_nil,and_true] at nd
  have f := two ma mb (by grind)
  have z : (Std.HashSet.ofList (pairs (core false))).contains
      ((item a).1 ^^^ (item b).1) = true := near ab
  simp only [f,z,Bool.not_true,Bool.false_or] at j
  have k := List.all_eq_true.mp j _ (u _ mc)
  simp only [two ma mc (by grind),two mb mc (by grind),Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Bool.not_eq_true'] at k
  have l := List.all_eq_true.mp k.2 _ (u _ md)
  simp only [two ma md (by grind),two mb md (by grind),two mc md (by grind),
    Bool.not_true,Bool.false_or,Bool.not_eq_true'] at l
  exact ⟨fun v => Bool.eq_false_iff.mp k.1.1 (near v),
    fun v => Bool.eq_false_iff.mp k.1.2 (near v),fun v => Bool.eq_false_iff.mp l (near v)⟩
end
end MC.Dense
