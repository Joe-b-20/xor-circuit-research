import CostPairs
import SlotFlow
namespace MC.PairRank
open MC.Short MC.Sharing MC.Mark MC.Innovations
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
attribute [local irreducible] MC.Innovations.lab MC.Mark.unary MC.Sharing.pairs slot
variable {f : Test} {a b c d x y z : Mask}

def Tri (f : Test) (x y z : Mask) := x ^^^ y = z → (f (slot x) ^^ f (slot y)) = f (slot z)
theorem triFlip (h : Tri f x y z) : Tri f y x z := by
  unfold Tri at *;rwa [BitVec.xor_comm y,Bool.xor_comm]
theorem triSwap (h : Tri f x y z) : Tri f x z y := by
  intro e
  have q := h (Mark.flip _ _ _ e)
  rw [← q,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem readOne (ad : Additive f) (o : One f z)
    (m : x ∈ pairs (core false)) (n : y ∈ pairs (core false)) (e : x ^^^ y = z) :
    f (slot z) = (f (Label x) ^^ f (Label y)) := by
  subst z
  have h := o _ (locate false m n)
  rw [ad] at h
  exact h

theorem getPair (ad : Additive f) (o : One f z) (m : z ∈ pairs (core false)) :
    f (slot z) = f (Label z) := by
  have h := readOne ad o m (pairZero false).1 (by simp)
  have p : Label 0 = 0 := (pairZero false).2
  rw [p,addZero ad,Bool.xor_false] at h;exact h

theorem readEdge (ad : Additive f) (m : edge x y) (r : across f x y) :
    (f (slot x) ^^ f (slot y)) = f (Label (x ^^^ y)) := by
  have h := r m
  unfold testEdge at h
  rw [ad,ad] at h
  exact Bool.xor_left_inj.mp (h.trans (Bool.xor_self _).symm)

theorem linkTri (ad : Additive f) (m : edge x y) (r : across f x y) (o : One f z) :
    Tri f x y z := by
  intro e;subst z
  exact (readEdge ad m r).trans (getPair ad o m).symm

theorem indirect (ad : Additive f) (e : edge a b) (p : across f a b)
    (u : edge a x) (r : across f a x) : across f b x := by
  intro q
  have aa := readEdge ad e p
  have bb := readEdge ad u r
  have cc : Label (a ^^^ b) ^^^ Label (a ^^^ x) = Label (b ^^^ x) :=
    pair_law e u q (by bv_decide)
  unfold testEdge
  rw [ad,ad,← cc,ad,← aa,← bb]
  generalize f (slot a) = g;generalize f (slot b) = h;generalize f (slot x) = i
  cases g <;> cases h <;> cases i <;> rfl

def contact (a b x : Mask) := edge a x ∨ edge b x
def Both (f : Test) (a b x : Mask) := across f a x ∧ across f b x

theorem eitherSide {a b x : Mask} (e : edge a b) :
    Cost 1 (fun f => across f a b → Both f a b x) := by
  by_cases m : edge a x
  · apply (bit (slot a ^^^ slot x ^^^ Label (a ^^^ x))).map
    intro f ad h p
    have r : across f a x := fun _ => h
    exact ⟨r,indirect ad e p m r⟩
  apply (bit (slot b ^^^ slot x ^^^ Label (b ^^^ x))).map
  exact fun _ _ h _ => ⟨fun k => (m k).elim,fun _ => h⟩

theorem meeting (ad : Additive f) (p : One f a) (q : One f b)
    (m : contact a b c) (n : contact a b d) (u : Both f a b c) (v : Both f a b d) :
    Tri f c d a := by
  intro h
  rcases m with r|r <;> rcases n with t|t
  · have k := readOne ad p r t (by rw [← h];bv_decide)
    rw [← readEdge ad r u.1,← readEdge ad t v.1] at k
    revert k;generalize f (slot a) = i;generalize f (slot c) = j;generalize f (slot d) = l
    cases i <;> cases j <;> cases l <;> decide
  · have k := readOne ad q r t (by rw [← h];bv_decide)
    rw [← readEdge ad r u.1,← readEdge ad t v.2] at k
    revert k;generalize f (slot a) = i;generalize f (slot c) = j;generalize f (slot d) = l;generalize f (slot b) = w
    cases i <;> cases j <;> cases l <;> cases w <;> decide
  · have k := readOne ad q r t (by rw [← h];bv_decide)
    rw [← readEdge ad r u.2,← readEdge ad t v.1] at k
    revert k;generalize f (slot a) = i;generalize f (slot c) = j;generalize f (slot d) = l;generalize f (slot b) = w
    cases i <;> cases j <;> cases l <;> cases w <;> decide
  · have k := readOne ad p r t (by rw [← h];bv_decide)
    rw [← readEdge ad r u.2,← readEdge ad t v.2] at k
    revert k;generalize f (slot a) = i;generalize f (slot c) = j;generalize f (slot d) = l;generalize f (slot b) = w
    cases i <;> cases j <;> cases l <;> cases w <;> decide
end MC.PairRank
