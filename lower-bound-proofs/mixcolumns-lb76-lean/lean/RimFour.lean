import RimEight
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane MC.Dense
set_option maxHeartbeats 4500000
attribute [local irreducible] bill colors Mark.unary Mark.make heavy
noncomputable section
open Classical
variable {gs : List Gate} {a b c d : Mask} {Q : Word}

structure Four (gs : List Gate) : Prop where
  nd : (pale gs).Nodup
  len : (pale gs).length = 4
  sub : pale gs ⊆ absent false gs
  heavy : ∀ x ∈ pale gs, item x ∈ Dense.heavy
  span : sums (Dense.targets false) ⊆ sums (bills false gs)
  exactSize : (bills false gs).length = 8

theorem freeAt (v₀ : Four gs)
    (ma : a ∈ absent false gs) (mb : b ∈ absent false gs) (ne : a ≠ b) :
    free (item a) (item b) = true := by
  have span := v₀.span
  have k := v₀.exactSize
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
  have f : (Dense.targets false).length = 8 ∧ (sums (Dense.targets false)).Nodup := independentColors false
  have nd := tightND f.2 (V:=sums (R.flatMap (bill false) ++ (bill false a ++ bill false b)))
    (fun _ m => v (span m)) (by rw [sumsize,sumsize,f.1,← u.length_eq,k])
  rw [free,decide_eq_true_eq]; exact suffix (R.flatMap (bill false)) (bill false a ++ bill false b) nd

theorem isolatedAt (v₀ : Four gs)
    (ma : a ∈ pale gs) (mb : b ∈ pale gs) (mc : c ∈ pale gs) (md : d ∈ pale gs)
    (nd : [a,b,c,d].Nodup) (ab : Five.Link false gs a b) :
    ¬ Five.Link false gs a c ∧ ¬ Five.Link false gs b c ∧ ¬ Five.Link false gs c d := by
  have sub := v₀.sub
  have u := v₀.heavy
  have two {x y} (i : x ∈ pale gs) (j : y ∈ pale gs) (k : x ≠ y) :=
    freeAt v₀ (sub i) (sub j) k
  have j := List.all_eq_true.mp (List.all_eq_true.mp Dense.finite.2 _ (u _ ma)) _ (u _ mb)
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

theorem twoFree (v₀ : Four gs) :
    ∃ a ∈ pale gs, ∃ b ∈ pale gs, ∃ c ∈ pale gs, ∃ d ∈ pale gs, [a,b,c,d].Nodup ∧
      ¬ Five.Link false gs a b ∧ ¬ Five.Link false gs a c ∧ ¬ Five.Link false gs a d ∧
      ¬ Five.Link false gs b c ∧ ¬ Five.Link false gs b d := by
  have nd := v₀.nd
  have n := v₀.len
  have arrange {U : Word} (l : U.length = 4) : ∃ a b c d : Mask, U = [a,b,c,d] := by
    match U with
    | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l
  by_cases pair : ∃ c ∈ pale gs, ∃ d ∈ pale gs, c ≠ d ∧ Five.Link false gs c d
  · obtain ⟨c,mc,d,md,ne,cd⟩ := pair
    have p := (List.perm_cons_erase mc).trans (.cons _
      (List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr md)))
    have size := p.length_eq
    have sub := p.symm.subset
    have v := p.nodup_iff.mp nd
    generalize (List.erase ((pale gs).erase c) d) = V at size sub v
    obtain ⟨a,b,e⟩ : ∃ a b, V = [a,b] := by
      match V with
      | [a,b] => exact ⟨a,b,rfl⟩
      | [] | [_] | _::_::_::_ => simp only [List.length_nil,List.length_cons] at size; omega
    subst V
    have ma := sub (by simp : a ∈ [c,d,a,b])
    have mb := sub (by simp : b ∈ [c,d,a,b])
    obtain ⟨ca,da,ab⟩ := isolatedAt v₀ mc md ma mb v cd
    obtain ⟨cb,db,_⟩ := isolatedAt v₀ mc md mb ma (by simp at v ⊢;grind) cd
    exact ⟨_,ma,_,mb,_,mc,_,md,by simp at v ⊢;grind,ab,fun i => ca i.sym,
      fun i => da i.sym,fun i => cb i.sym,fun i => db i.sym⟩
  obtain ⟨a,b,c,d,e⟩ := arrange n
  rw [e] at nd
  have no {x y} (i : x ∈ pale gs) (j : y ∈ pale gs) (k : x ≠ y) :
      ¬ Five.Link false gs x y := fun l => pair ⟨_,i,_,j,k,l⟩
  have ma : a ∈ pale gs := by simp [e]
  have mb : b ∈ pale gs := by simp [e]
  have mc : c ∈ pale gs := by simp [e]
  have md : d ∈ pale gs := by simp [e]
  refine ⟨_,ma,_,mb,_,mc,_,md,nd,no ma mb ?_,no ma mc ?_,no ma md ?_,no mb mc ?_,no mb md ?_⟩ <;>
    simp at nd <;> grind


theorem fiveHoles (v₀ : Four gs) (n : Q.Nodup) (sub : pale gs ⊆ Q) :
    10 ≤ (holes false gs Q).length := by
  obtain ⟨a,ma,b,mb,c,mc,d,md,nd,ab,ac,ad,bc,bd⟩ := twoFree v₀
  have aQ : a ∈ Q := sub ma
  have i : [b,c,d] ⊆ Q := by simp [show b ∈ Q from sub mb,show c ∈ Q from sub mc,show d ∈ Q from sub md]
  have w := List.nodup_cons.mp nd
  have low := remove (t:=false) (gs:=gs) n aQ w.2 i w.1 (by
    intro x j
    simp only [List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl|rfl <;> assumption)
  have j : [b,c,d] ⊆ Q.erase a := fun x m =>
    (List.mem_erase_of_ne (show x ≠ a from fun e => w.1 (e ▸ m))).mpr (i m)
  obtain ⟨bj,u⟩ := List.cons_subset.mp j
  obtain ⟨v,k⟩ := List.nodup_cons.mp w.2
  have mid := remove (t:=false) (gs:=gs) (n.erase a) bj k u v (by
    intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> assumption)

  simp only [List.length_nil,List.length_cons] at low mid
  omega

theorem manyHoles (v₀ : Four gs) (ok : Run false gs) (fr : Fresh gs) :
    10 ≤ vacancies false gs ∧ (0 < sat gs → 18 ≤ vacancies false gs) := by
  have nd : (absent false gs).Nodup := (evenND fr).filter _
  refine ⟨fiveHoles v₀ nd v₀.sub,?_⟩
  intro h
  unfold sat at h
  obtain ⟨v,i⟩ := List.exists_mem_of_length_pos (show 0 < (loaded false gs).length by omega)
  have m : v ∈ absent false gs := (List.mem_filter.mp i).1
  have nv : v ∉ pale gs := by
    intro j
    have p : neighbors false gs v = [] := by simpa [pale] using (List.mem_filter.mp j).2
    have t := of_decide_eq_true (List.mem_filter.mp i).2
    rw [localZ,p] at t
    simp [total] at t
  have k := remove (t:=false) (gs:=gs) nd m v₀.nd v₀.sub nv
    (fun y j => incompatible ok.1 fr i (v₀.heavy y j))
  have l := fiveHoles v₀ (nd.erase v) (fun x j =>
    (List.mem_erase_of_ne (show x ≠ v from fun e => nv (e ▸ j))).mpr (v₀.sub j))
  rw [v₀.len] at k
  unfold vacancies
  omega

theorem closeEight (c : Case gs) (q : num gs = 8) (b : cost gs = 0) : False := by
  obtain ⟨s,_,k,i,v,a⟩ := eightEnd c q b
  have g := shape c
  have no (h) (m : h ∈ helpers false gs) (z : rCount false gs h = 0) : False := by
    have u := g.good h m
    have := (smallBlock c g m z).2 s
    unfold degree at u
    omega
  obtain ⟨J,len,span⟩ := fund (L:=bills false gs) c.ok (List.Subset.refl _)
    (fun h m z => False.elim (no h m z))
  unfold cost at b
  rw [List.eq_nil_of_length_eq_zero (show J.length = 0 by omega),List.nil_append] at span
  have l : Dense.busy false gs + (pale gs).length = num gs :=
    Five.splitLength _ (fun e => decide (neighbors false gs e ≠ []))
  unfold A K at *
  have four : (pale gs).length = 4 := by omega
  have nd : (absent false gs).Nodup := (evenND c.fr).filter _
  have z : Four gs := ⟨nd.filter _,four,fun _ j => (List.mem_filter.mp j).1,
    allHeavy c.ok c.fr (by omega),span,by omega⟩
  have := manyHoles z c.ok c.fr
  omega
end
#print axioms MC.Rim.closeEight
end MC.Rim
