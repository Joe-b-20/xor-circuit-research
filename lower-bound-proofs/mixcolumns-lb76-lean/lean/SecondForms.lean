import DoubleLow
import TrimTime
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
def hole (F : List Gate) (x : Mask) := x &&& stripe 1 ∉ stage F

def fits (F : List Gate) (x : Mask) :=
  x ∈ primary (col 2) ∨ x &&& stripe 1 = 0 ∨ (x &&& stripe 2 = 0 ∧ ¬hole F x)

theorem cases2 (q : x ∈ primary (col 2)) :
    x = 0x04040602 ∨ x = 0x04060204 ∨ x = 0x06020404 ∨ x = 0x02040406 := by
  rw [show primary (col 2) = [0x04040602,0x04060204,0x06020404,0x02040406] by decide] at q
  simpa using q

theorem needOne (t : a ∈ primary (col 2)) (eq : a = x ^^^ y)
    (m : x ≠ 0) (n : y ≠ 0) (h : hole F a) (r : fits F x) (s : fits F y) : False := by
  have v := cases2 t
  have u (z : Mask) (q : fits F z) : (z = 0x04040602 ∨ z = 0x04060204 ∨ z = 0x06020404 ∨ z = 0x02040406) ∨
      z &&& stripe 1 = 0 ∨ (z &&& stripe 2 = 0 ∧ z &&& stripe 1 ≠ a &&& stripe 1) := by
    rcases q with w|w|⟨w,j⟩
    · exact .inl (cases2 w)
    · exact .inr (.inl w)
    exact .inr (.inr ⟨w,fun e => j (by unfold hole; rw [e];exact h)⟩)
  have p := u x r
  have q := u y s
  unfold stripe at p q
  bv_decide

theorem twoUse (ta : a ∈ primary (col 2)) (tb : b ∈ primary (col 2)) (ne : a ≠ b)
    (eq : a = x ^^^ y) (eq' : b = x ^^^ z) (ty : y ≠ b) (n : x ≠ 0)
    (h : hole F (a ^^^ b)) (r : fits F y) (s : fits F z) : False := by
  have v := cases2 ta
  have w := cases2 tb
  have u (k : Mask) (q : fits F k) : (k = 0x04040602 ∨ k = 0x04060204 ∨ k = 0x06020404 ∨ k = 0x02040406) ∨
      k &&& stripe 1 = 0 ∨ (k &&& stripe 2 = 0 ∧ k &&& stripe 1 ≠ (a ^^^ b) &&& stripe 1) := by
    rcases q with j|j|⟨i,j⟩
    · exact .inl (cases2 j)
    · exact .inr (.inl j)
    exact .inr (.inr ⟨i,fun e => j (by unfold hole; rw [e];exact h)⟩)
  have p := u y r
  have q := u z s
  unfold stripe at p q
  bv_decide
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
