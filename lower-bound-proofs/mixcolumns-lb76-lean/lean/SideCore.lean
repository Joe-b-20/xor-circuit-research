import Std
namespace MC.Side

abbrev Val := BitVec 8
def base : List Val := [0,1,2,4,8,16,32,48,64,80,96,112,128,144,160,176,192,208,224,240]
def targets : List Val := [51,102,204,153,62,109,203,151]

inductive Reach (H : List Val) : Val → Prop
| base {x} : x ∈ base → Reach H x
| step {x y} : Reach H x → Reach H y → (x ^^^ y ∈ targets ∨ x ^^^ y ∈ H) → Reach H (x ^^^ y)

end MC.Side
