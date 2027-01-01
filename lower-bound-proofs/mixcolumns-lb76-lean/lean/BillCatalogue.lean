import ColorSpan
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev Item := Mask × Word
def decode (D : Mark.Dict) (x : Mask) : Item :=
  let C := Reverse.palette false (Mark.bucket D false x)
  (x,C.tail.map (C.headD 0 ^^^ ·))

def collect (D : Mark.Dict) : List Item :=
  D.toList.filterMap fun p =>
    let a := decode D p.1
    if a.2.length = 2 then some a else none

def heavy := collect (Mark.make (Mark.tagged false))
def item (x : Mask) := (x,bill false x)

theorem toCollect {D : Mark.Dict} {x : Mask} (h : (decode D x).2.length = 2) :
    decode D x ∈ collect D := by
  cases e : D[x]? with
  | none => simp [decode,Mark.bucket,e,Reverse.palette,distinct] at h
  | some w =>
    exact List.mem_filterMap.mpr ⟨(x,w),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e,
      by simp [h]⟩

theorem toHeavy {x : Mask} (h : (bill false x).length = 2) : item x ∈ heavy := by
  unfold item heavy
  unfold bill colors Mark.unary at *
  generalize Mark.make (Mark.tagged false) = D at *
  exact toCollect (D:=D) (x:=x) h

def free (a b : Item) := decide (sums (a.2 ++ b.2)).Nodup
def checkFour :=
  let P := Std.HashSet.ofList (pairs (core false))
  let V := heavy
  let clean := fun a b : Item => !free a b || !P.contains (a.1 ^^^ b.1)
  V.all fun a => V.all fun b => clean a b ||
    V.all fun c => !free a c || !free b c ||
      (!P.contains (a.1 ^^^ c.1) && !P.contains (b.1 ^^^ c.1) &&
        V.all fun d => !free a d || !free b d || clean c d)

theorem finite : heavy.length = 44 ∧ checkFour = true := by native_decide
end MC.Dense
