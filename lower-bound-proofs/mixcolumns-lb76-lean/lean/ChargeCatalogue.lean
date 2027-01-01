import ColorCount
namespace MC.Reverse.Four
open MC.Short MC.Sharing
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

/-- Count the distinct unordered four-term representations of labels whose
projected color can vary. Repeated occurrences of a term cancel. -/
def sizeAt (D : Mark.Dict) (l : Mask) :=
  (palette false (Mark.bucket D false l)).tail.length

def entries :=
  let D := Mark.make (Mark.tagged false)
  (Sharing.table (core false)).toList.flatMap fun p =>
    (core false).flatMap fun b =>
      if 0 < sizeAt D (p.1 ^^^ b) then
        p.2.map fun w => (p.1 ^^^ b,insertBit b w)
      else []

def countCap (x : Mask) (k : Nat) := if x = 0x10101010 then 4 else k+1

def formCap (x : Mask) := countCap x (bill false x).length

def pool (x : Mask) := (((buildForms entries)[x]?).getD []).take (formCap x)

def check :=
  let D := Mark.make (Mark.tagged false)
  let V := entries
  let M := buildForms V
  V.all fun p => (((M[p.1]?).getD []).take (countCap p.1 (sizeAt D p.1))).contains p.2

theorem accepted : check = true := by native_decide

end MC.Reverse.Four
