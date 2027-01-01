import Joins
namespace MC.PairRank
open MC.Short MC.Sharing MC.Mark
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
attribute [local irreducible] MC.Innovations.lab MC.Mark.unary MC.Sharing.pairs slot
variable {f : Test} {a b c d x y z : Mask}

def Cross (f : Test) (a b c d : Mask) :=
    Both f a b c ∧ Both f a b d ∧ Tri f c d a ∧ Tri f c d b

theorem emptySide (n : ¬contact a b c) : Both f a b c :=
  ⟨fun h => (n (.inl h)).elim, fun h => (n (.inr h)).elim⟩

theorem anyThird (x y : Mask) : Cost 1 (fun f => ∀ z, Tri f x y z) := by
  apply (bit (slot x ^^^ slot y ^^^ slot (x ^^^ y))).map
  intro f ad h z e
  subst z
  rw [ad,ad] at h
  exact Bool.xor_left_inj.mp (h.trans (Bool.xor_self _).symm)

theorem bothCross (e : edge a b) :
    Cost 2 (fun f => Bundle a b f → Cross f a b c d) := by
  by_cases m : contact a b c
  · by_cases n : contact a b d
    · apply ((eitherSide (x:=c) e).and (eitherSide (x:=d) e)).map
      intro f ad h u
      obtain ⟨i,j,r⟩ := u
      obtain ⟨o,p⟩ := h.1 r
      obtain ⟨q,s⟩ := h.2 r
      exact ⟨⟨o,p⟩,⟨q,s⟩,meeting ad i j m n ⟨o,p⟩ ⟨q,s⟩,
        meeting ad j i (Or.symm m) (Or.symm n) ⟨p,o⟩ ⟨s,q⟩⟩
    apply ((eitherSide (x:=c) e).and (anyThird c d)).map
    exact fun _ _ h u => ⟨h.1 u.2.2,emptySide n,h.2 a,h.2 b⟩
  apply ((eitherSide (x:=d) e).and (anyThird c d)).map
  exact fun _ _ h u => ⟨emptySide m,h.1 u.2.2,h.2 a,h.2 b⟩

def Cover (L : Word) (f : Test) :=
  (∀ x ∈ L, One f x) ∧ (∀ x ∈ L, ∀ y ∈ L, across f x y) ∧
    (∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, Tri f x y z)

theorem reflAcross (ad : Additive f) (x : Mask) : across f x x := by
  intro _
  have q : Label 0 = 0 := (pairZero false).2
  unfold testEdge
  rw [show slot x ^^^ slot x = 0 by simp,show x ^^^ x = 0 by simp,q]
  exact (show f (0 ^^^ 0) = false by rw [ad,addZero ad]; rfl)

theorem sameTri (ad : Additive f) (x : Mask) (o : One f z) : Tri f x x z :=
  linkTri ad (by unfold edge;rw [show x ^^^ x = 0 by simp];exact (pairZero false).1) (reflAcross ad _) o

theorem complete (ad : Additive f) (p : Bundle a b f) (q : Bundle c d f) (r : Cross f a b c d)
    (u : Tri f a b c) (v : Tri f a b d) : Cover [a,b,c,d] f := by
  obtain ⟨oa,ob,ab⟩ := p
  obtain ⟨oc,od,cd⟩ := q
  obtain ⟨⟨ac,bc⟩,⟨ad',bd⟩,w,t⟩ := r
  have h : ∀ x ∈ [a,b,c,d], One f x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro _ m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨h,?_,?_⟩
  · intro x mx y my
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mx my
    rcases mx with rfl|rfl|rfl|rfl <;> rcases my with rfl|rfl|rfl|rfl <;>
      first | assumption | exact reflAcross ad _ | apply across_flip;assumption
  intro x mx y my z mz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mx my mz
  rcases mx with rfl|rfl|rfl|rfl <;> rcases my with rfl|rfl|rfl|rfl <;>
    rcases mz with rfl|rfl|rfl|rfl <;>
      first | assumption
            | apply sameTri ad;assumption
            | apply triSwap;apply sameTri ad;assumption
            | apply triFlip;apply triSwap;apply sameTri ad;assumption
            | apply triFlip;assumption
            | apply triSwap;assumption
            | apply triFlip;apply triSwap;assumption
            | apply triSwap;apply triFlip;assumption
            | apply triSwap;apply triFlip;apply triSwap;assumption

theorem joined (e : edge a b) (c d : Mask) : Cost 11 (Cover [a,b,c,d]) := by
  apply (((cheap e).and (usual c d)).and (bothCross (c:=c) (d:=d) e)).map
  intro f ad h
  obtain ⟨⟨p,q⟩,s⟩ := h
  exact complete ad p q (s p) (linkTri ad e p.2.2 q.1) (linkTri ad e p.2.2 q.2.1)
end MC.PairRank
