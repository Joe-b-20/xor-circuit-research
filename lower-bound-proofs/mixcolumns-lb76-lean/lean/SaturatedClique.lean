import LoneClique
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {a b c : Gate}

/-- When two mixed labels agree outside the window, the third label of
    any equation containing both carries no exterior information. -/
theorem samePairOnly (p : Valid F)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (ab : a ≠ b) (eq : ext M a = ext M b) (u : val a ∈ eqn g) (v : val b ∈ eqn g) :
    ∀ j ∈ carriers F B M, val j ∈ eqn g → j = a ∨ j = b := by
  have d : val a ≠ val b := fun e => ab (sameGate p.fr (mx mb).1 (mx ma).1 e)
  intro j m l
  rcases coverEq u v d _ l with s|s|s
  · exact .inl (sameGate p.fr (mx ma).1 (mx m).1 s)
  · exact .inr (sameGate p.fr (mx mb).1 (mx m).1 s)
  exact False.elim ((mx m).2.2.2 (by unfold ext at *;bv_decide))

theorem saturatedClique (p : Valid F) (w : Window B M)
    (basis : (sums (L.map (ext M))).Nodup)
    (n : 2 ≤ (surplus F B M L).length)
    (full : (tickets (surplus F B M L)).length ≤ (altered F B M).length) :
    ∃ D : List Gate, D ⊆ carriers F B M ∧ 3 ≤ D.length ∧ D.Nodup ∧
      (∀ a ∈ D, ∀ b ∈ D, a ≠ b → Linked F M a b) ∧
      (∀ g, Pays F B M g → ∀ j ∈ carriers F B M, val j ∈ eqn g → j ∈ D) := by
  let S := surplus F B M L
  have tbl := fullTable p w basis full
  obtain ⟨c,mc,lc,h⟩ := loneClique p w basis tbl n
  have dn : S.Nodup := ((gatesND p.fr).filter _).filter _
  have nc : c ∉ S := fun t => (surpInfo t).2 lc
  have links (a) (ma : a ∈ S) : Linked F M c a := by
    obtain ⟨g,q,u⟩ := tbl.lone a ma
    exact (h a ma g q u).2.1
  have ee (a) (ma : a ∈ S) (b) (mb : b ∈ S) : ext M a = ext M b :=
    (links _ ma).1.symm.trans (links _ mb).1
  refine ⟨c::S,List.cons_subset.mpr ⟨mc,fun _ t => (surpInfo t).1⟩,
    by rw [List.length_cons];unfold S;omega,List.nodup_cons.mpr ⟨nc,dn⟩,?_,?_⟩
  · intro a ua b ub ne
    rcases List.mem_cons.mp ua with rfl|ma
    · exact links _ ((List.mem_cons.mp ub).resolve_left (Ne.symm ne))
    rcases List.mem_cons.mp ub with rfl|mb
    · exact (links _ ma).flip
    obtain ⟨g,q,u,v,_⟩ := tbl.pair a ma b mb ne
    exact twoLinked p w q (surpInfo ma).1 (surpInfo mb).1 ne u v
      (samePairOnly p (surpInfo ma).1 (surpInfo mb).1 ne (ee _ ma _ mb) u v)
  intro g q j m t
  obtain ⟨a,ma,u⟩ := q.hasSurplus p w basis
  by_cases z : LoneLabel F B M L g a
  · rcases (h a ma g q z).2.2 j m t with j1|j2
    · exact List.mem_cons.mpr (.inl j1)
    exact List.mem_cons_of_mem _ (j2.symm ▸ ma)
  have more : ∃ b ∈ S, a ≠ b ∧ val b ∈ eqn g := by
    apply Classical.byContradiction;intro no
    apply z
    refine ⟨u,?_⟩
    intro b mb i
    by_cases l : b ∈ L
    · exact .inl l
    exact .inr (Classical.byContradiction fun e => no
      ⟨b,List.mem_filter.mpr ⟨mb,decide_eq_true l⟩,Ne.symm e,i⟩)
  obtain ⟨b,mb,d,v⟩ := more
  apply List.mem_cons_of_mem
  rcases samePairOnly p (surpInfo ma).1 (surpInfo mb).1 d (ee _ ma _ mb) u v j m t with rfl|rfl
  · exact ma
  exact mb

#print axioms saturatedClique
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
