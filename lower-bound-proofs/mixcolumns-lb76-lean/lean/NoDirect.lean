import NoSaturation
import SpillUnique
import NullityPrice
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {a b c : Gate}

theorem Linked.flip (h : Linked F M a b) : Linked F M b a := by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with e | e | ⟨j,m,e⟩
  · exact .inr (.inl e)
  · exact .inl e
  exact .inr (.inr ⟨j,m,e.swap⟩)

private theorem parentPair (p : Valid F) (ma : a ∈ carriers F B M)
    (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (ne : a ≠ b) (eq : ext M a = ext M b) (x : Child a c) (y : Child b c) : False := by
  have k := (mx mc).2.2.2
  have z : val a ≠ val b := fun e => ne (sameGate p.fr (mx mb).1 (mx ma).1 e)
  unfold ext at eq k
  unfold Child at x y
  unfold val at *
  bv_decide

private theorem noPairChain (p : Reduced F) (ma : a ∈ carriers F B M)
    (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (ab : a ≠ b) (i : Linked F M a b) (j : Linked F M a c)
    (x : Child a b) (y : Child b c) : False := by
  have pa : EitherGate b (val a) (val b ^^^ val a) := childPair x
  have pb : EitherGate c (val b) (val c ^^^ val b) := childPair y
  rcases j.2 with z|z|⟨g,m,q⟩
  · exact parentPair p.valid ma mb mc ab i.1 z y
  · have l := pa.earlier p.valid (mx mb).1
    have h := pb.earlier p.valid (mx mc).1
    have r : EitherGate a (val c) (val a ^^^ val c) := childPair z
    have t := r.earlier p.valid (mx ma).1
    omega
  exact p.noUndo _ (mx mb).1 _ (mx mc).1 _ m _ _ _ pa.swap pb q.swap

private theorem noPairFork (p : Reduced F) (ma : a ∈ carriers F B M)
    (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (ab : a ≠ b) (ac : a ≠ c) (i : Linked F M a b) (j : Linked F M a c)
    (k : Linked F M b c) (x : Child a b) (y : Child a c) : False := by
  have pa : EitherGate b (val a) (val b ^^^ val a) := childPair x
  have pb : EitherGate c (val a) (val c ^^^ val a) := childPair y
  rcases k.2 with z|z|⟨g,m,q⟩
  · exact parentPair p.valid ma mb mc ab i.1 y z
  · exact parentPair p.valid ma mc mb ac j.1 x z
  exact p.noTriangle _ (mx mb).1 _ (mx mc).1 _ m _ _ _ pa.swap pb.swap q

private theorem oneChild (p : Reduced F) (ma : a ∈ carriers F B M)
    (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (ab : a ≠ b) (ac : a ≠ c) (i : Linked F M a b) (j : Linked F M a c)
    (k : Linked F M b c) (x : Child a b) :
    ¬ Child b a ∧ ¬ Child c a ∧ ¬ Child a c ∧ ¬ Child b c := by
  exact ⟨noCycle p.valid (mx ma).1 (mx mb).1 x,
    fun y => noPairChain p mc ma mb (Ne.symm ac) j.flip k.flip y x,
    noPairFork p ma mb mc ab ac i j k x,
    noPairChain p ma mb mc ab i j x⟩

theorem fewChild (p : Reduced F) (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (mc : c ∈ carriers F B M) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (i : Linked F M a b) (j : Linked F M a c) (k : Linked F M b c) :
    ∃ u ∈ [a,b,c], ∃ v ∈ [a,b,c], u ≠ v ∧ (∀ x ∈ [a,b,c], ¬ Child x u) ∧
      (∀ x ∈ [a,b,c], ¬ Child x v) := by
  have aa := irreflexive p.valid (mx ma).1
  have bb := irreflexive p.valid (mx mb).1
  have cc := irreflexive p.valid (mx mc).1
  have x := oneChild p ma mb mc ab ac i j k
  have y := oneChild p mb ma mc (Ne.symm ab) bc i.flip k j
  have l := oneChild p mc ma mb (Ne.symm ac) (Ne.symm bc) j.flip k.flip i
  have n := oneChild p mc mb ma (Ne.symm bc) (Ne.symm ac) k.flip j.flip i.flip

  by_cases u : Child a b
  · obtain ⟨ba,ca,aq,bq⟩ := x u
    exact ⟨a,by simp,c,by simp,ac,by simp [aa,ba,ca],by simp [aq,bq,cc]⟩
  by_cases v : Child b a
  · obtain ⟨ba,ca,aq,bq⟩ := y v
    exact ⟨b,by simp,c,by simp,bc,by simp [bb,ba,ca],by simp [aq,bq,cc]⟩
  by_cases w : Child c a
  · obtain ⟨ba,ca,aq,bq⟩ := l w
    exact ⟨b,by simp,c,by simp,bc,by simp [u,bb,aq],by simp [ba,ca,cc]⟩
  by_cases t : Child c b
  · obtain ⟨ba,ca,aq,bq⟩ := n t
    exact ⟨a,by simp,c,by simp,ac,by simp [aa,v,w],by simp [ba,ca,cc]⟩
  exact ⟨a,by simp,b,by simp,ab,by simp [aa,v,w],by simp [u,bb,t]⟩

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
