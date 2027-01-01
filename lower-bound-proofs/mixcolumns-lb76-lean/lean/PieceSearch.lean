import PieceLow

namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000

abbrev Item := Flag × Nat
abbrev Pool := List Item
def saving (a : Flag) := 12 - weight a
def prior (a b : Item) := decide (b.2 ≤ a.2)
def compatible (a b : Item) := (a.1 &&& b.1) == 0

def uniqueItems : Pool → Pool
  | [] => []
  | x::xs => if xs.contains x then uniqueItems xs else x::uniqueItems xs

theorem uniqueMem {a : Item} {U : Pool} (m : a ∈ U) : a ∈ uniqueItems U := by
  induction U with
  | nil => simp at m
  | cons x U ih =>
    rw [uniqueItems]
    split
    · rename_i k
      rcases List.mem_cons.mp m with rfl|h
      · exact ih (List.contains_iff_mem.mp k)
      exact ih h
    rcases List.mem_cons.mp m with rfl|h
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih h)

def select (a : Flag) : Option Item :=
  let w := weight a
  if w == 6 || w == 8 || w == 10 then some (a,12-w) else none

def pool (t : Bool) := (uniqueItems ((raw t 5).filterMap select)).mergeSort prior

theorem entry {W : Word} {t : Bool} (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0)
    (l : 0 < W.length) (h : W.length < 12) :
    (code t W,12-W.length) ∈ pool t := by
  have j := shortest n s z
  have k := evenWord s z
  apply (List.mergeSort_perm _ _).mem_iff.mpr
  apply uniqueMem
  refine List.mem_filterMap.mpr ⟨_,rawHit n s z (by omega : W.length ≤ 2*5),?_⟩
  have r : W.length = 6 ∨ W.length = 8 ∨ W.length = 10 := by omega
  simp only [select,weightCode n s]
  rcases r with e|e|e <;> rw [e] <;> rfl

/-- Exclude the first entry, or take it and retain only disjoint possibilities. -/
def possible (n goal : Nat) (V : Pool) : Bool :=
  if goal == 0 then true else
  match V with
  | [] => false
  | x::xs =>
    if n*x.2 < goal then false else
    possible n goal xs ||
      possible (n-1) (goal-x.2) (xs.filter (compatible x))
termination_by V.length
decreasing_by
  · simp
  · have := List.length_filter_le (compatible x) xs; simp; omega

def stats (t : Bool) :=
  let V := pool t
  ((V.filter fun x => x.2 == 6).length,(V.filter fun x => x.2 == 4).length,
    (V.filter fun x => x.2 == 2).length,possible 9 44 V)

end MC.Pieces
