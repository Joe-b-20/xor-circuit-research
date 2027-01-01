import Tracked
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def insertBit (a : Mask) : Word → Word
  | [] => [a]
  | x::xs => if a = x then xs else if a < x then a::x::xs else x::insertBit a xs

theorem insertEval (a : Mask) (xs : Word) (f : Mask → Bool) :
    parity f (insertBit a xs) = (f a ^^ parity f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [insertBit]
    split
    · rename_i p;subst x;simp [parity]
    split
    · rfl
    change (f x ^^ parity f (insertBit a xs)) = (f a ^^ (f x ^^ parity f xs))
    rw [ih,Bool.xor_left_comm]

def project (t : Bool) (x : Mask) := if t then x else x &&& 0xfffffdb6#32
def palette (t : Bool) (w : Word) := distinct (w.map (project t))
def colors (t : Bool) (x : Mask) := palette t (Mark.unary t x)
def bill (t : Bool) (x : Mask) := (colors t x).tail.map ((colors t x).headD 0 ^^^ ·)
def wide (t : Bool) := if t then 1 else 2

def paletteTest (t : Bool) :=
  let M := Mark.make (Mark.tagged t)
  M.toList.all fun p => decide ((palette t (Mark.bucket M t p.1)).tail.length ≤ wide t)

theorem paletteOK (t : Bool) : paletteTest t = true := by cases t <;> native_decide

theorem capBill (t : Bool) (x : Mask) : (bill t x).length ≤ wide t := by
  let M := Mark.make (Mark.tagged t)
  rw [bill,List.length_map]
  cases e : M[x]? with
  | none =>
    change (palette t (Mark.bucket M t x)).tail.length ≤ _
    simp [Mark.bucket,e,palette,distinct]
  | some w =>
    exact of_decide_eq_true (List.all_eq_true.mp (paletteOK t) (x,w)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e))

def candidates (t : Bool) :=
  (Sharing.table (core t)).toList.filter fun p => decide (2 ≤ p.2.length)
def forms (t : Bool) :=
  (candidates t).flatMap fun p => (core t).flatMap fun b =>
    p.2.map fun w => (p.1 ^^^ b,insertBit b w)
def buildForms (S : List (Mask × Word)) : Sharing.Table :=
  S.foldl (fun M p =>
    let old := M[p.1]?.getD []
    if old.contains p.2 then M else M.insert p.1 (p.2::old)) (∅ : Sharing.Table)
def six (M : Sharing.Table) (x : Mask) := (M[x]?.getD []).take 6

def checkForms (t : Bool) :=
  let S := forms t
  let M := buildForms S
  let U := Mark.make (Mark.tagged t)
  S.all fun p => (six M p.1).contains p.2 &&
    (palette t (Mark.bucket U t p.1)).tail.isEmpty

theorem formsOK (t : Bool) : checkForms t = true := by cases t <;> native_decide

theorem formEntry {t : Bool} {h b : Mask} {w : Word}
    (k : 2 ≤ (((Sharing.table (core t))[h]?).getD []).length)
    (m : w ∈ ((Sharing.table (core t))[h]?).getD []) (ib : b ∈ core t) :
    insertBit b w ∈ six (buildForms (forms t)) (h ^^^ b) ∧ bill t (h ^^^ b) = [] := by
  have p : (h,((Sharing.table (core t))[h]?).getD []) ∈ candidates t := by
    refine List.mem_filter.mpr ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_,decide_eq_true k⟩
    cases e : (Sharing.table (core t))[h]? with
    | none => simp [e] at k
    | some v => rfl
  have u : (h ^^^ b,insertBit b w) ∈ forms t := List.mem_flatMap.mpr ⟨_,p,
    List.mem_flatMap.mpr ⟨b,ib,List.mem_map.mpr ⟨w,m,rfl⟩⟩⟩
  obtain ⟨i,j⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp (formsOK t) _ u)
  have z : (colors t (h ^^^ b)).tail = [] := List.isEmpty_iff.mp j
  exact ⟨List.contains_iff_mem.mp i,by rw [bill,z];rfl⟩
end MC.Reverse
