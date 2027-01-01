import LastColors
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 3400000
attribute [local irreducible] core helpers Five.Link pale
noncomputable section
open Classical
variable {gs : List Gate} {a b c d : Mask}

theorem twoIsolated (ok : Run false gs) (fr : Fresh gs) (br : Branch false gs)
    (s : Strict false gs) :
    ∃ a ∈ pale gs, ∃ b ∈ pale gs, ∃ c ∈ pale gs, ∃ d ∈ pale gs, [a,b,c,d].Nodup ∧
      ¬ Five.Link false gs a b ∧ ¬ Five.Link false gs a c ∧ ¬ Five.Link false gs a d ∧
      ¬ Five.Link false gs b c ∧ ¬ Five.Link false gs b d := by
  obtain ⟨nd,n,_,_⟩ := paleInfo ok fr br s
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
    obtain ⟨ca,da,ab⟩ := sparse ok fr br s mc md ma mb v cd
    obtain ⟨cb,db,_⟩ := sparse ok fr br s mc md mb ma (by simp at v ⊢;grind) cd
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

theorem impossible (ok : Run false gs) (fr : Fresh gs)
    (br : Branch false gs) (s : Strict false gs) : False := by
  obtain ⟨a,ma,b,mb,c,mc,d,md,nd,ab,ac,ad,bc,bd⟩ := twoIsolated ok fr br s
  have sub := (paleInfo ok fr br s).2.2.1
  let Q := absent false gs
  have n : Q.Nodup := (evenND fr).filter _
  have q : Q.length = 8 := br.2.1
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
  have qa := List.length_erase_of_mem aQ
  have qb := List.length_erase_of_mem bj
  have hi := atSix ok.1 fr s (Q:=(Q.erase a).erase b)
    (fun _ m => List.mem_of_mem_erase (List.mem_of_mem_erase m))
    ((n.erase a).erase b) (by omega)
  have cap := (allowance ok fr br s).2.2
  have pos := (allowance ok fr br s).1
  change 2*slack false gs + ((holes false gs Q).length : Int) ≤ 2*(Q.length : Int)-4 at cap
  simp only [List.length_nil,List.length_cons] at low mid
  omega

theorem eliminate {t : Bool} (ok : Run t gs) (fr : Fresh gs)
    (br : Branch t gs) (s : Strict t gs) : False := by
  obtain ⟨rfl,_⟩ := last ok fr br s
  exact impossible ok fr br s

theorem no75 {F T : List Gate} {e a : Int} (h : Stable F T e a) (n : F.length = 75) : False := by
  rcases force h n with ⟨⟨x,q,u,v,y,k,_⟩,s⟩|⟨⟨x,q,u,v,y,k,_⟩,s⟩
  · exact eliminate h.forward (freshLeast h.forward h.minimum) ⟨x,q,u,v,y,k⟩ s
  exact eliminate h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum)) ⟨x,q,u,v,y,k⟩ s
end
#print axioms MC.Dense.no75
end MC.Dense
