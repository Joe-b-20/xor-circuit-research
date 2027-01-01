import Std
namespace MC.Head
abbrev Val := BitVec 8

def fixed : List Val := [62,109,203,151]
def reps : List (List Val) :=
  [[153,51,85],[170,51,85],[51,204,85],[51,85,255],
   [153,51,102],[51,102,255],[170,51,204],[170,51,255]]

inductive Reach (T H : List Val) : Val → Prop
| base {x} : x ∈ ([0,1,2,4,8,16,32,64,128] : List Val) → Reach T H x
| step {x y} : Reach T H x → Reach T H y → (x ^^^ y ∈ T ∨ x ^^^ y ∈ H) → Reach T H (x ^^^ y)
end MC.Head
