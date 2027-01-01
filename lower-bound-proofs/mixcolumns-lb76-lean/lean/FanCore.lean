import Quartets
namespace MC.Five
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

abbrev Index := Std.HashMap Mask Word
def directory (t : Bool) : Index :=
  Std.HashMap.ofList ((core t).flatMap fun a =>
    ((core t).filter (· != a)).map fun b => (a ^^^ b,[a,b]))

def readPair (M : Index) (x : Mask) := M[x]?.getD []
def tri (M : Index) (x y : Mask) :=
  reduceWord (readPair M x ++ readPair M y ++ readPair M (x ^^^ y))
def triangle (t : Bool) (a b c : Mask) :=
  tri (directory t) (a ^^^ b) (a ^^^ c)

def checkPairs (t : Bool) :=
  let M := directory t
  (core t).all fun a => (core t).all fun b =>
    a == b || M[a ^^^ b]? == some [a,b] || M[a ^^^ b]? == some [b,a]

theorem encoded (t : Bool) : checkPairs t := by cases t <;> native_decide

theorem readOK {t : Bool} {a b : Mask} (i : a ∈ core t) (j : b ∈ core t) (k : a ≠ b) :
    (directory t).contains (a ^^^ b) = true ∧
    ∀ f, parity f (readPair (directory t) (a ^^^ b)) = (f a ^^ f b) := by
  have u := List.all_eq_true.mp (List.all_eq_true.mp (encoded t) _ i) _ j
  simp only [Bool.or_eq_true,beq_iff_eq,k,false_or] at u
  rcases u with u|u
  · constructor
    · exact Std.HashMap.mem_iff_contains.mp (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [u];rfl))
    intro f
    simp [readPair,u,parity]
  constructor
  · exact Std.HashMap.mem_iff_contains.mp (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [u];rfl))
  intro f
  simp [readPair,u,parity,Bool.xor_comm]

def distinct3 (a b c : Word) := (a != b && a != c && b != c)

def rim (M : Index) (x : Mask) :=
  M.keys.filter fun y => M.contains (x ^^^ y) && !(tri M x y).isEmpty

/-- Relative to the first vertex, the other four labels differ by x,y,z,w.
Check three triples of triangle words. Each triple must be pairwise distinct
if no four of the labels are in one helper block. -/
def conflict (M : Index) (x y z w : Mask) :=
  let b := fun u => x ^^^ u
  !(distinct3 (tri M x y) (tri M x z) (tri M x w) &&
    distinct3 (tri M y z) (tri M y w) (tri M z w) &&
    distinct3 (tri M (b y) (b z)) (tri M (b y) (b w)) (tri M (b z) (b w)))

def pass (M : Index) (x : Mask) :=
  let L := rim M x
  L.all fun y => L.all fun z => !(M.contains (y ^^^ z)) ||
    L.all fun w => !(M.contains (y ^^^ w) && M.contains (z ^^^ w)) || conflict M x y z w

def tableOK (t : Bool) :=
  let M := directory t
  M.keys.all (pass M)

-- separate computation

theorem test {M : Index} (ok : M.keys.all (pass M)) {x y z w : Mask}
    (mx : M.contains x) (my : M.contains y) (mz : M.contains z) (mw : M.contains w)
    (xy : M.contains (x ^^^ y)) (xz : M.contains (x ^^^ z)) (xw : M.contains (x ^^^ w))
    (yz : M.contains (y ^^^ z)) (yw : M.contains (y ^^^ w)) (zw : M.contains (z ^^^ w))
    (u : tri M x y ≠ []) (v : tri M x z ≠ []) (p : tri M x w ≠ []) :
    conflict M x y z w := by
  have key {a} (h : M.contains a) := Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_contains.mpr h)
  have inRim {a} (ma : M.contains a) (i : M.contains (x ^^^ a)) (j : tri M x a ≠ []) :
      a ∈ rim M x := by
    exact List.mem_filter.mpr ⟨key ma,by simp [i,j]⟩
  have r := List.all_eq_true.mp ok x (key mx)
  have s := List.all_eq_true.mp (List.all_eq_true.mp r _ (inRim my xy u)) _ (inRim mz xz v)
  simp only [yz,Bool.not_true,Bool.false_or] at s
  simpa only [yw,zw,Bool.and_self,Bool.not_true,Bool.false_or] using
    List.all_eq_true.mp s _ (inRim mw xw p)

end MC.Five
