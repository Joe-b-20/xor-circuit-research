import TripleLiftCore
namespace MC.Side.TripleLift
open OddLift (free)

inductive Build (a : N) (H : List Val) : Val → Prop
  | base {x} : x ∈ free → Build a H x
  | step {x y} : Build a H x → Build a H y → (x ^^^ y ∈ targets ∨ x ^^^ y ∈ H) →
    Build a H (x ^^^ y)
  | jump {x y} : Build a H x → low y = a → low x = low y → (y ∈ targets ∨ y ∈ H) → Build a H y

variable {a : N} {A H : List Val} {t : Val}
theorem Build.rename (p : Build a A t) (s : A ⊆ H) : Build a H t := by
  induction p with
  | base m => exact .base m
  | step _ _ m u v => exact .step u v (m.imp_right fun w => s w)
  | jump _ m n h u => exact .jump u m n (h.imp_right fun w => s w)

theorem Build.mem (p : Build a A t) : t ∈ free ∨ t ∈ targets ∨ t ∈ A := by
  cases p with
  | base m => exact .inl m
  | step _ _ m => exact .inr m
  | jump _ _ _ m => exact .inr m
end MC.Side.TripleLift
