import InnerStar
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M T : Mask} {a b c : Gate} {f : Mask → Mask}

namespace Inner
variable (S : Inner F r M a)
include S

theorem sequence (p : Timely F) (w : Window (singleBlock r) M) :
    ∃ b ∈ carriers F (singleBlock r) M, ∃ c ∈ carriers F (singleBlock r) M,
      [a,b,c].Nodup ∧ Child a b ∧ Child b c := by
  obtain ⟨c,t,ne,miss⟩ : ∃ c ∈ carriers F (singleBlock r) M, c ≠ a ∧ ¬Child a c := by
    apply Classical.byContradiction;intro d
    exact noSingleStar p w (a:=a) ⟨S.root,S.same,fun j m z =>
      Classical.byContradiction fun i => d ⟨j,m,z,i⟩⟩
  obtain ⟨b,m,q⟩ := S.incoming _ t ne
  have ba : b ≠ a := fun e => miss (e ▸ q)
  have bc : b ≠ c := fun e => irreflexive p.valid (mx t).1 (e ▸ q)
  have nd : [a,b,c].Nodup := by simp [Ne.symm ba,Ne.symm ne,bc]
  obtain ⟨j,u,l⟩ := S.incoming _ m ba
  refine ⟨b,m,c,t,nd,?_,q⟩
  rcases capThree S.cap S.root m t nd u with e|e|e <;> subst j
  · exact l
  · exact (irreflexive p.valid (mx m).1 l).elim
  exact (noCycle p.valid (mx m).1 (mx t).1 q l).elim

theorem noPair (p : Timely F) (w : Window (singleBlock r) M)
    (m : g ∈ F) (u : across F whole (singleBlock r) g)
    {h k : Gate} (l : h ∈ carriers F (singleBlock r) M)
    (d : k ∈ carriers F (singleBlock r) M) (e : EitherGate g (val h) (val k)) : False := by
  obtain ⟨b,mb,c,mc,nd,ab,bc⟩ := S.sequence p w
  have edge {i j : Gate} (mj : j ∈ F) (t : Child i j) (q : EitherGate g (val i) (val j)) : False :=
    noBack p.valid m mj q.swap.left t q.result
  have long (q : EitherGate g (val c) (val a)) : False := by
    have b1 : EitherGate b (val a) (val b ^^^ val a) := childPair ab
    exact Trim.noUndo p (mx mb).1 (mx mc).1 m b1.swap (childPair bc) q
  have ne : h ≠ k := fun w => acrossNonzero p.valid u (by rw [e.result,w];simp)
  rcases capThree S.cap S.root mb mc nd l with f1|f1|f1 <;> subst h <;>
    rcases capThree S.cap S.root mb mc nd d with e1|e1|e1 <;> subst k
  · contradiction
  · exact edge (mx mb).1 ab e
  · exact long e.swap
  · exact edge (mx mb).1 ab e.swap
  · contradiction
  · exact edge (mx mc).1 bc e
  · exact long e
  · exact edge (mx mc).1 bc e.swap
  contradiction

theorem closed (p : Timely F) (w : Window (singleBlock r) M) :
    LocalClosed F (singleBlock r) M := by
  intro g m u t
  by_cases l : g.1 &&& M = g.1
  · exact ⟨l,by unfold val at t;bv_decide⟩
  exfalso
  have r2 : g.2 &&& M ≠ g.2 := by unfold val at t;bv_decide
  by_cases j : g.1 &&& M = 0
  · have q : g.2 &&& M ≠ 0 := by have := acrossNonzero p.valid u;unfold val at t this;bv_decide
    obtain ⟨c,mc,h,_⟩ := mixedParent p.valid w m u (.inr rfl) r2 q
    apply S.noClean g m c mc
    right;refine ⟨?_,h.symm⟩
    rw [←S.same _ mc];unfold ext;rw [h];unfold val at t;bv_decide
  obtain ⟨b,mb,h,_⟩ := mixedParent p.valid w m u (.inl rfl) l j
  by_cases q : g.2 &&& M = 0
  · apply S.noClean g m b mb
    left;refine ⟨h.symm,?_⟩
    rw [←S.same _ mb];unfold ext;rw [h];unfold val at t;bv_decide
  obtain ⟨c,mc,k,_⟩ := mixedParent p.valid w m u (.inr rfl) r2 q
  exact S.noPair p w m u mb mc (.inl ⟨h.symm,k.symm⟩)

end Inner
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
