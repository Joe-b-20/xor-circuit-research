import LastBound
import TrimTime
namespace MC.Cut.Strip.Fold.Triad.Fifth
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
def hole (F : List Gate) (x : Mask) := x &&& stripe 4 ∉ stage F

def fits (F : List Gate) (x : Mask) :=
  x ∈ primary (col 5) ∨ x &&& stripe 4 = 0 ∨ (x &&& stripe 5 = 0 ∧ ¬hole F x)

theorem cases5 (q : x ∈ primary (col 5)) :
    x = 0x20203010 ∨ x = 0x20301020 ∨ x = 0x30102020 ∨ x = 0x10202030 := by
  rw [show primary (col 5) = [0x20203010,0x20301020,0x30102020,0x10202030] by decide] at q
  simpa using q

theorem needOne (t : a ∈ primary (col 5)) (eq : a = x ^^^ y)
    (m : x ≠ 0) (n : y ≠ 0) (h : hole F a) (r : fits F x) (s : fits F y) : False := by
  have v := cases5 t
  have u (z : Mask) (q : fits F z) : (z = 0x20203010 ∨ z = 0x20301020 ∨ z = 0x30102020 ∨ z = 0x10202030) ∨
      z &&& stripe 4 = 0 ∨ (z &&& stripe 5 = 0 ∧ z &&& stripe 4 ≠ a &&& stripe 4) := by
    rcases q with w|w|⟨w,j⟩
    · exact .inl (cases5 w)
    · exact .inr (.inl w)
    exact .inr (.inr ⟨w,fun e => j (by unfold hole; rw [e];exact h)⟩)
  have p := u x r
  have q := u y s
  unfold stripe at p q
  bv_decide

theorem twoUse (ta : a ∈ primary (col 5)) (tb : b ∈ primary (col 5)) (ne : a ≠ b)
    (eq : a = x ^^^ y) (eq' : b = x ^^^ z) (ty : y ≠ b) (n : x ≠ 0)
    (h : hole F (a ^^^ b)) (r : fits F y) (s : fits F z) : False := by
  have v := cases5 ta
  have w := cases5 tb
  have u (k : Mask) (q : fits F k) : (k = 0x20203010 ∨ k = 0x20301020 ∨ k = 0x30102020 ∨ k = 0x10202030) ∨
      k &&& stripe 4 = 0 ∨ (k &&& stripe 5 = 0 ∧ k &&& stripe 4 ≠ (a ^^^ b) &&& stripe 4) := by
    rcases q with j|j|⟨i,j⟩
    · exact .inl (cases5 j)
    · exact .inr (.inl j)
    exact .inr (.inr ⟨i,fun e => j (by unfold hole; rw [e];exact h)⟩)
  have p := u y r
  have q := u z s
  unfold stripe at p q
  bv_decide
end
end MC.Cut.Strip.Fold.Triad.Fifth
