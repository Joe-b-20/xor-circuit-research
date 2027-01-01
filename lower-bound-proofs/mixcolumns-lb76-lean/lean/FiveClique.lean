import Thin
import FiveTable
namespace MC.Five
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 3000000
attribute [local irreducible] directory core oddMask readPair helpers absent tri

variable {t : Bool} {gs : List Gate} {Q L : Word} {a b c d e h : Mask}

theorem Thin.nonempty (k : Thin t gs Q) (ma : a ∈ Q) (mb : b ∈ Q) (mc : c ∈ Q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (no : ¬Triple t gs a b c) :
    triangle t a b c ≠ [] := by
  intro eq
  refine no (forceTriple k.wf k.fr (k.sub ma) (k.sub mb) (k.sub mc) ab ac bc
      (k.adj ma mb ab) (k.adj ma mc ac) (k.adj mb mc bc) ?_)
  intro h mh f tag;rw [eq];rfl

theorem Thin.someTriple (k : Thin t gs Q) (ma : a ∈ Q) (mb : b ∈ Q) (mc : c ∈ Q)
    (md : d ∈ Q) (me : e ∈ Q) (n : [a,b,c,d,e].Nodup) :
    Triple t gs a b c ∨ Triple t gs a b d ∨ Triple t gs a b e := by
  by_cases l : Triple t gs a b c
  · exact .inl l
  by_cases r : Triple t gs a b d
  · exact .inr (.inl r)
  refine .inr (.inr (Classical.byContradiction fun j => ?_))
  have s := k.fan ma mb mc md me n
  simp at n
  have p := k.spokes ma mc md me (by simp;grind)
  have q := k.spokes mb mc md me (by simp;grind)
  obtain ⟨⟨ab,ac,ad,ae⟩,⟨bc,bd,be⟩,⟨cd,ce⟩,de⟩ := n
  have diff (x y : Mask) : (a ^^^ x) ^^^ (a ^^^ y) = x ^^^ y := by bv_decide
  have found {i j : Mask} (x : i ∈ Q) (y : j ∈ Q) (z : i ≠ j) := pairFound (k.adj x y z) z
  have rest {i j : Mask} (x : i ∈ Q) (y : j ∈ Q) (z : i ≠ j) :
      (directory t).contains ((a ^^^ i) ^^^ (a ^^^ j)) := by rw [diff];exact found x y z
  have out := test (M:=directory t) (computed t) (found ma mb ab) (found ma mc ac)
    (found ma md ad) (found ma me ae) (rest mb mc bc) (rest mb md bd) (rest mb me be)
    (rest mc md cd) (rest mc me ce) (rest md me de)
    (k.nonempty ma mb mc ab ac bc l) (k.nonempty ma mb md ab ad bd r)
    (k.nonempty ma mb me ab ae be j)
  unfold triangle at p q s
  simp only [conflict,diff,s,p,q,Bool.and_self,Bool.not_true] at out
  contradiction

theorem Thin.incompatible (k : Thin t gs Q) (ma : a ∈ Q) (mb : b ∈ Q) (mc : c ∈ Q)
    (md : d ∈ Q) (me : e ∈ Q) (n : [a,b,c,d,e].Nodup) (j : Triple t gs a b c) : False := by
  simp at n
  have v : Triple t gs a d e := by
    rcases k.someTriple ma md mb mc me (by simp;grind) with u|u|u
    · exact False.elim (k.noTwo ma mb mc md (by simp;grind) j u.swap.rotate)
    · exact False.elim (k.noTwo ma mc mb md (by simp;grind) j.swap.rotate u.swap.rotate)
    exact u
  have w : Triple t gs b d e := by
    rcases k.someTriple mb md ma mc me (by simp;grind) with u|u|u
    · exact False.elim (k.noTwo mb ma mc md (by simp;grind) j.swap u.swap.rotate)
    · exact False.elim (k.noTwo mb mc ma md (by simp;grind) j.rotate u.swap.rotate)
    exact u
  exact k.noTwo md me ma mb (by simp;grind) v.rotate w.rotate

theorem Thin.four (k : Thin t gs Q) : Q.length ≤ 4 := by
  match Q with
  | a::b::c::d::e::L =>
    have n : [a,b,c,d,e].Nodup := by have z := k.nd; simp at z ⊢; grind
    have ma : a ∈ a::b::c::d::e::L := by simp
    have mb : b ∈ a::b::c::d::e::L := by simp
    have mc : c ∈ a::b::c::d::e::L := by simp
    have md : d ∈ a::b::c::d::e::L := by simp
    have me : e ∈ a::b::c::d::e::L := by simp
    exfalso
    rcases k.someTriple ma mb mc md me n with u|u|u
    · exact k.incompatible ma mb mc md me n u
    · exact k.incompatible ma mb md mc me (by simp at n ⊢;grind) u
    exact k.incompatible ma mb me mc md (by simp at n ⊢;grind) u
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp

theorem atMostThree (wf : wellFormed gs) (fr : Fresh gs) (mh : h ∈ helpers t gs)
    (ma : a ∈ absent t gs) (out : ¬ Touch gs (core t) h a) (nd : L.Nodup)
    (sub : L ⊆ absent t gs) (meet : ∀ b ∈ L, Touch gs (core t) h b)
    (adj : ∀ b ∈ L, Link t gs a b) : L.length ≤ 3 := by
  refine outside_three wf fr (fun _ i => (helperOk i).1) mh (miss ma) nd ?_
  intro b mb
  obtain ⟨i,u,v,w⟩ := adj b mb
  have ne : i ≠ h := by rintro rfl;exact out v
  obtain ⟨x,m,j⟩ := meet b mb
  obtain ⟨y,n,k⟩ := w
  obtain ⟨z,p,l⟩ := v
  exact ⟨miss (sub mb),i,u,ne,x,m,y,n,z,p,j,k,l⟩

/-- Every clique on five or more missing labels lies in one helper block. -/
theorem five_block (wf : wellFormed gs) (fr : Fresh gs) (s : Q ⊆ absent t gs)
    (nd : Q.Nodup) (adj : Clique t gs Q) (big : 5 ≤ Q.length) :
    ∃ h ∈ helpers t gs, ∀ x ∈ Q, Touch gs (core t) h x := by
  have someBig : ∃ h ∈ helpers t gs, 3 < (links t gs h Q).length := by
    apply Classical.byContradiction
    intro no
    have k : Thin t gs Q := ⟨wf,fr,s,nd,adj,fun h m =>
      Nat.le_of_not_gt fun l => no ⟨h,m,l⟩⟩
    have := k.four;omega
  obtain ⟨h,m,r⟩ := someBig
  refine ⟨h,m,?_⟩
  intro x mx
  apply Classical.byContradiction
  intro out
  refine Nat.not_le_of_gt r (atMostThree wf fr m (s mx) out (nd.filter _)
    (fun _ i => s (linkMem.mp i).1) (fun _ i => (linkMem.mp i).2) ?_)
  intro b i
  exact adj mx (linkMem.mp i).1 (by rintro rfl; exact out (linkMem.mp i).2)

#print axioms MC.Five.five_block
end MC.Five
