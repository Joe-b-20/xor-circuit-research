import Std
namespace MC.Belt
abbrev Val := BitVec 8

def targets : List Val := [14,13,11,7,48,96,192,144,227,214,188,121]

inductive Reach (H : List Val) : Val → Prop
| base {x} : x ∈ ([0,1,2,4,8,16,32,64,128] : List Val) → Reach H x
| step {x y} : Reach H x → Reach H y → (x ^^^ y ∈ targets ∨ x ^^^ y ∈ H) → Reach H (x ^^^ y)

end MC.Belt
