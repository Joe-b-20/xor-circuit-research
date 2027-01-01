import FanCore
import Accounts
import Paths
namespace MC.Five
open MC.Short MC.Sharing MC.Reverse
attribute [local irreducible] directory triangle core oddMask readPair helpers
set_option maxHeartbeats 4000000

def Link (t : Bool) (gs : List Gate) (a b : Mask) :=
  ∃ h ∈ helpers t gs, Touch gs (core t) h a ∧ Touch gs (core t) h b

def Triple (t : Bool) (gs : List Gate) (a b c : Mask) :=
  ∃ h ∈ helpers t gs, Touch gs (core t) h a ∧ Touch gs (core t) h b ∧ Touch gs (core t) h c

variable {t : Bool} {gs : List Gate} {a b c d e h i p : Mask} {f : Mask → Bool}

theorem Link.sym (j : Link t gs a b) : Link t gs b a := by
  obtain ⟨x,m,u,v⟩ := j
  exact ⟨x,m,v,u⟩

theorem Triple.rotate (j : Triple t gs a b c) : Triple t gs b c a := by
  obtain ⟨x,m,u,v,w⟩ := j
  exact ⟨x,m,v,w,u⟩

theorem Triple.swap (j : Triple t gs a b c) : Triple t gs b a c := by
  obtain ⟨x,m,u,v,w⟩ := j
  exact ⟨x,m,v,u,w⟩

theorem miss (m : a ∈ absent t gs) : Missing gs (core t) (helpers t gs) a := by
  have o := (unlisted m).1
  refine ⟨fun j => ?_,fun j => ?_,fun j => (unlisted m).2 (repListed j)⟩
  · rw [boundary_odd t _ j] at o;contradiction
  rw [(helperOk j).2] at o;contradiction

theorem tagTouch (mh : h ∈ helpers t gs) (mp : p ∈ absent t gs)
    (mi : i ∈ helpers t gs) (ma : a ∈ absent t gs)
    (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag h p (eqn g))
    (v : Touch gs (core t) i a) :
    ∃ x ∈ core t, x = i ^^^ a ∧ f x = (f i ^^ f a ^^ (decide (h = i) && decide (p = a))) := by
  obtain ⟨x,u,g,m,r⟩ := v
  have hx : h ≠ x := fun e => (helperOk mh).1 (e.symm ▸ u)
  have ha : h ≠ a := fun e => (miss ma).2.1 (e ▸ mh)
  have pi : p ≠ i := fun e => (miss mp).2.1 (e.symm ▸ mi)
  have px : p ≠ x := fun e => (miss mp).1 (e.symm ▸ u)
  have j := readFlag tag m r
  have l : Sharing.flag h p [i,x,a] = (decide (h = i) && decide (p = a)) := by
    simp [Sharing.flag,hx,ha,pi,px]
  rw [l] at j
  refine ⟨x,u,?_,?_⟩
  · have := eqn_xor r;bv_decide
  bv_decide

theorem pairFound (u : Link t gs a b) (ab : a ≠ b) :
    (directory t).contains (a ^^^ b) = true := by
  obtain ⟨j,_,⟨x,m,g,_,v⟩,y,n,k,_,w⟩ := u
  have := eqn_xor v
  have := eqn_xor w
  have eq : a ^^^ b = x ^^^ y := by bv_decide
  have ne : x ≠ y := by bv_decide
  rw [eq];exact (readOK m n ne).1

theorem tagPair (mh : h ∈ helpers t gs) (mp : p ∈ absent t gs)
    (mi : i ∈ helpers t gs) (ma : a ∈ absent t gs) (mb : b ∈ absent t gs)
    (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag h p (eqn g))
    (ab : a ≠ b) (v : Touch gs (core t) i a) (w : Touch gs (core t) i b) :
    parity f (readPair (directory t) (a ^^^ b)) =
      (f a ^^ f b ^^ (decide (h=i) && (decide (p=a) ^^ decide (p=b)))) := by
  obtain ⟨x,m,ex,l⟩ := tagTouch mh mp mi ma tag v
  obtain ⟨y,n,ey,r⟩ := tagTouch mh mp mi mb tag w
  have eq : a ^^^ b = x ^^^ y := by bv_decide
  have ne : x ≠ y := by bv_decide
  rw [eq,(readOK m n ne).2 f,l,r]
  bv_decide

theorem triRead (t : Bool) (a b c : Mask) (f : Mask → Bool) :
    parity f (triangle t a b c) =
    (parity f (readPair (directory t) (a ^^^ b)) ^^
      parity f (readPair (directory t) (a ^^^ c)) ^^ parity f (readPair (directory t) (b ^^^ c))) := by
  rw [triangle,tri,reduceEval,parity_append,parity_append,
    show (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c by bv_decide]

theorem BoolXorCycle (x y z : Bool) : (x ^^ y ^^ z) = (z ^^ x ^^ y) := by bv_decide

theorem rotateRead (t : Bool) (a b c : Mask) (f : Mask → Bool) :
    parity f (triangle t a b c) = parity f (triangle t b c a) := by
  rw [triRead,triRead,BitVec.xor_comm b a,BitVec.xor_comm c a]
  exact BoolXorCycle _ _ _

theorem away (mh : h ∈ helpers t gs) (mp : p ∈ absent t gs)
    (ma : a ∈ absent t gs) (mb : b ∈ absent t gs) (mc : c ∈ absent t gs)
    (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (r : Link t gs a b) (s : Link t gs a c) (u : Link t gs b c)
    (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag h p (eqn g)) :
    parity f (triangle t a b c) = false := by
  obtain ⟨i,mi,x,y⟩ := r
  obtain ⟨j,mj,w,z⟩ := s
  obtain ⟨k,mk,v,l⟩ := u
  rw [triRead,tagPair mh mp mi ma mb tag ab x y,tagPair mh mp mj ma mc tag ac w z,
    tagPair mh mp mk mb mc tag bc v l]
  simp only [decide_eq_false pa,decide_eq_false pb,decide_eq_false pc]
  bv_decide

theorem forceTriple (wf : wellFormed gs) (fr : Fresh gs)
    (ma : a ∈ absent t gs) (mb : b ∈ absent t gs) (mc : c ∈ absent t gs)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (r : Link t gs a b) (s : Link t gs a c) (u : Link t gs b c)
    (van : ∀ h ∈ helpers t gs, ∀ f, (∀ g ∈ gs, parity f (eqn g) = Sharing.flag h c (eqn g)) →
      parity f (triangle t a b c) = false) : Triple t gs a b c := by
  obtain ⟨i,mi,x,y⟩ := r
  obtain ⟨j,mj,w,z⟩ := s
  obtain ⟨k,mk,v,l⟩ := u
  obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag j c)
  have t0 := van j mj f tag
  rw [triRead,tagPair mj mc mi ma mb tag ab x y,tagPair mj mc mj ma mc tag ac w z,
    tagPair mj mc mk mb mc tag bc v l] at t0
  by_cases a0 : j = k
  · subst k;exact ⟨j,mj,w,v,z⟩
  simp only [decide_eq_false (Ne.symm ac),decide_eq_false (Ne.symm bc),
    decide_eq_false a0] at t0
  exfalso;bv_decide
end MC.Five
