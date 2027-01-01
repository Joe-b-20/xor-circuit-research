import ColorFunding
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 2900000
set_option maxRecDepth 8000

def delta (C : Word) := C.tail.map (C.headD 0 ^^^ ·)
def oneBit :=
  let D := Mark.make (Mark.tagged true)
  D.toList.all fun p =>
    (delta (Reverse.palette true (Mark.bucket D true p.1))).all (· == 15#32)

theorem oneBitOK : oneBit = true := by native_decide

theorem oneBitAt (D : Mark.Dict)
    (a : D.toList.all (fun p =>
      (delta (Reverse.palette true (Mark.bucket D true p.1))).all (· == 15#32)) = true)
    (x : Mask) : ∀ w ∈ delta (Reverse.palette true (Mark.bucket D true x)), w = 15#32 := by
  cases e : D[x]? with
  | none => simp [Mark.bucket,e,Reverse.palette,distinct,delta]
  | some w =>
    have u := List.all_eq_true.mp a (x,w) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e)
    exact fun _ i => beq_iff_eq.mp (List.all_eq_true.mp u _ i)

theorem transposed (gs : List Gate) : sums (bills true gs) ⊆ sums [15#32] := by
  apply included
  intro v m
  obtain ⟨x,_,i⟩ := List.mem_flatMap.mp m
  have k : ∀ w ∈ bill true x, w = 15#32 :=
    oneBitAt (Mark.make (Mark.tagged true)) oneBitOK x
  rw [k _ i];exact memberSum List.mem_cons_self

end MC.Dense
