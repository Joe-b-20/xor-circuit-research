import Parts
namespace MC.Slices
open MC.Distance
set_option maxHeartbeats 16000000
set_option maxRecDepth 11000

def small3 (a b c : Mask) :=
  rainbow a b c ∧ rainbow (mix a) (mix b) (mix c) ∧
  wt (a ||| b ||| c) + wt (mix a ||| mix b ||| mix c) ≤ 24

theorem turn {a b c : Mask} (h : small3 a b c) : small3 (rot a) (rot b) (rot c) := by
  have rotate (u : Mask) : mix (rot u) = rot (mix u) := by
    unfold mix xtime rot;unfold Mask at *;bv_decide
  have rr (x y z : Mask) (p : rainbow x y z) : rainbow (rot x) (rot y) (rot z) := by
    unfold rainbow rot at *;unfold Mask at *;bv_decide
  have s (x y z : Mask) : wt (rot x ||| rot y ||| rot z) = wt (x ||| y ||| z) := by
    rw [← rotWt (x ||| y ||| z)]
    apply congrArg wt
    unfold rot;unfold Mask at *;bv_decide
  unfold small3
  rw [rotate,rotate,rotate,s,s]
  exact ⟨rr _ _ _ h.1,rr _ _ _ h.2.1,h.2.2⟩

def high (x y z : Mask) :=
  slice 7 x y z = top ∨ slice 7 (rot x) (rot y) (rot z) = top ∨
  slice 7 (rot (rot x)) (rot (rot y)) (rot (rot z)) = top ∨
  slice 7 (rot (rot (rot x))) (rot (rot (rot y))) (rot (rot (rot z))) = top

theorem low {a b c : Mask} (h : small3 a b c) : ¬ high a b c := by
  have impossible {x y z : Mask} (b : small3 x y z) (e : slice 7 x y z = top) : False :=
    (by have := normalized b.1 b.2.1 e; have := b.2.2; omega)
  rintro (m|m|m|m)
  · exact impossible h m
  · exact impossible (turn h) m
  · exact impossible (turn (turn h)) m
  exact impossible (turn (turn (turn h))) m

def Disjoint (a b c d : Mask) :=
  a &&& b = 0 ∧ a &&& c = 0 ∧ a &&& d = 0 ∧ b &&& c = 0 ∧ b &&& d = 0 ∧ c &&& d = 0
def Four (v a b c d : Mask) :=
  Disjoint a b c d ∧
  Disjoint (mix a ^^^ v) (mix b ^^^ v) (mix c ^^^ v) (mix d ^^^ v) ∧
  wt (a ^^^ b ^^^ c ^^^ d) + wt (mix (a ^^^ b ^^^ c ^^^ d)) ≤ 24

theorem fourLow {v a b c d : Mask} (f : Four v a b c d) :
    ¬ high (a ^^^ b) (a ^^^ c) (a ^^^ d) := by
  have lem (x y z w : Mask) (h : Disjoint x y z w) :
      rainbow (x ^^^ y) (x ^^^ z) (x ^^^ w) ∧
      (x ^^^ y ||| x ^^^ z ||| x ^^^ w) = x ^^^ y ^^^ z ^^^ w := by
    unfold Disjoint at h; unfold rainbow; unfold Mask at *;bv_decide
  obtain ⟨h,k,l⟩ := f
  obtain ⟨s,p⟩ := lem _ _ _ _ h
  obtain ⟨t,q⟩ := lem _ _ _ _ k
  have e (x y : Mask) : x ^^^ v ^^^ (y ^^^ v) = x ^^^ y := by bv_decide
  have z (x y w u : Mask) : x ^^^ v ^^^ (y ^^^ v) ^^^ (w ^^^ v) ^^^ (u ^^^ v) = x ^^^ y ^^^ w ^^^ u := by bv_decide
  rw [e,e,e] at t
  rw [z,e,e,e] at q
  apply low
  unfold small3
  rw [mixAdd,mixAdd,mixAdd,p,q]
  simp only [mixAdd] at l
  exact ⟨s,t,l⟩

theorem flip {v a b c d : Mask} (f : Four v a b c d) : Four v b a c d := by
  unfold Four at *
  rw [BitVec.xor_comm b a]
  exact ⟨by have p := f.1; unfold Disjoint at p ⊢;bv_decide,
    by have p := f.2.1; unfold Disjoint at p ⊢;bv_decide,f.2.2⟩
theorem cycle {v a b c d : Mask} (f : Four v a b c d) : Four v b c d a := by
  unfold Four at *
  rw [show b ^^^ c ^^^ d ^^^ a = a ^^^ b ^^^ c ^^^ d by ac_rfl]
  exact ⟨by have p := f.1; unfold Disjoint at p ⊢;bv_decide,
    by have p := f.2.1; unfold Disjoint at p ⊢;bv_decide,f.2.2⟩
end MC.Slices
