import TriangleRead
import Incidences

namespace MC.Five
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 2200000
attribute [local irreducible] directory triangle core oddMask readPair helpers absent

def Clique (t : Bool) (gs : List Gate) (Q : Word) :=
  ∀ ⦃a b⦄, a ∈ Q → b ∈ Q → a ≠ b → Link t gs a b

structure Thin (t : Bool) (gs : List Gate) (Q : Word) : Prop where
  wf : wellFormed gs
  fr : Fresh gs
  sub : Q ⊆ absent t gs
  nd : Q.Nodup
  adj : Clique t gs Q
  small : ∀ h ∈ helpers t gs, (links t gs h Q).length ≤ 3

variable {t : Bool} {gs : List Gate} {Q : Word} {a b c d e h : Mask}

theorem Thin.noTwo (k : Thin t gs Q) (ma : a ∈ Q) (mb : b ∈ Q) (mc : c ∈ Q) (md : d ∈ Q)
    (n : [a,b,c,d].Nodup) (l : Triple t gs a b c) (r : Triple t gs a b d) : False := by
  obtain ⟨x,m,ia,ib,ic⟩ := l
  obtain ⟨y,u,ja,jb,jd⟩ := r
  by_cases j : x = y
  · subst y
    have sub : [a,b,c,d] ⊆ links t gs x Q := by
      simp only [List.cons_subset,List.nil_subset,and_true]
      exact ⟨linkMem.mpr ⟨ma,ia⟩,linkMem.mpr ⟨mb,ib⟩,linkMem.mpr ⟨mc,ic⟩,linkMem.mpr ⟨md,jd⟩⟩
    have := Nat.le_trans (subLen n sub) (k.small x m)
    contradiction
  have := oneCommon k.wf k.fr (helperOk m).1 (helperOk u).1 j (helperOk m).2 ia ib ja jb
  simp only [this,List.nodup_cons,List.mem_cons, true_or, not_true_eq_false, false_and] at n

theorem Thin.differ (k : Thin t gs Q) (ma : a ∈ Q) (mb : b ∈ Q) (mc : c ∈ Q) (md : d ∈ Q)
    (n : [a,b,c,d].Nodup)
    (same : ∀ f, parity f (triangle t a b c) = parity f (triangle t a b d)) : False := by
  apply k.noTwo ma mb mc md n
  all_goals
    simp at n
    obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := n
  · refine forceTriple k.wf k.fr (k.sub ma) (k.sub mb) (k.sub mc) ab ac bc
      (k.adj ma mb ab) (k.adj ma mc ac) (k.adj mb mc bc) ?_
    intro h mh f tag
    rw [same]
    exact away mh (k.sub mc) (k.sub ma) (k.sub mb) (k.sub md) (Ne.symm ac) (Ne.symm bc) cd
      ab ad bd (k.adj ma mb ab) (k.adj ma md ad) (k.adj mb md bd) tag
  refine forceTriple k.wf k.fr (k.sub ma) (k.sub mb) (k.sub md) ab ad bd
    (k.adj ma mb ab) (k.adj ma md ad) (k.adj mb md bd) ?_
  intro h mh f tag
  rw [← same]
  exact away mh (k.sub md) (k.sub ma) (k.sub mb) (k.sub mc) (Ne.symm ad) (Ne.symm bd) (Ne.symm cd)
    ab ac bc (k.adj ma mb ab) (k.adj ma mc ac) (k.adj mb mc bc) tag

theorem Thin.fan (k : Thin t gs Q) (ma : a ∈ Q) (mb : b ∈ Q) (mc : c ∈ Q) (md : d ∈ Q)
    (me : e ∈ Q) (n : [a,b,c,d,e].Nodup) :
    distinct3 (triangle t a b c) (triangle t a b d) (triangle t a b e) := by
  simp at n
  simp only [distinct3,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨fun eq => k.differ ma mb mc md (by simp;grind) ?_,
    fun eq => k.differ ma mb mc me (by simp;grind) ?_⟩,
    fun eq => k.differ ma mb md me (by simp;grind) ?_⟩
  all_goals intro f; rw [eq]

theorem swapRead (t : Bool) (a b c : Mask) (f : Mask → Bool) :
    parity f (triangle t a b c) = parity f (triangle t a c b) := by
  rw [triRead,triRead,BitVec.xor_comm c b]
  exact (show ∀ x y z : Bool, (x ^^ y ^^ z) = (y ^^ x ^^ z) by intros;bv_decide) _ _ _

theorem Thin.spokes (k : Thin t gs Q) (ma : a ∈ Q) (mb : b ∈ Q) (mc : c ∈ Q) (md : d ∈ Q)
    (n : [a,b,c,d].Nodup) :
    distinct3 (triangle t a b c) (triangle t a b d) (triangle t a c d) := by
  simp at n
  simp only [distinct3,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨fun eq => k.differ ma mb mc md (by simp;grind) ?_,
    fun eq => k.differ ma mc mb md (by simp;grind) ?_⟩,
    fun eq => k.differ ma md mb mc (by simp;grind) ?_⟩
  · intro f; rw [eq]
  · intro f; rw [swapRead t a c b,eq]
  intro f;rw [swapRead t a d b,swapRead t a d c,eq]

end MC.Five
