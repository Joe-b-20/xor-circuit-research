import BeltWrap
namespace MC.Cut.Strip.Fold.Triad.Wrap
abbrev Val := BitVec 8
inductive Reach (H : List Val) : Val → Prop
| base {x} : x ∈ base → Reach H x
| step {x y} : Reach H x → Reach H y → (x ^^^ y ∈ targets ∨ x ^^^ y ∈ H) → Reach H (x ^^^ y)
end MC.Cut.Strip.Fold.Triad.Wrap
