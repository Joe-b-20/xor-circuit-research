import ShortPresentation
import Triples
import SlotBudget

/-! Specialize the presentation theorem to both AES orientations.
The only slot values charged up front are nonzero even masks that
cannot be written as the XOR of two boundary signals. -/
namespace MC.Short
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def bitParity (is : List Nat) (x : Mask) :=
  is.foldr (fun i r => x.getLsbD i ^^ r) false
def oddMask := bitParity (List.range 32)

theorem odd_additive : Additive oddMask := by
  intro x y
  unfold oddMask
  generalize List.range 32 = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    unfold bitParity at *
    simp only [List.foldr_cons,ih]
    rw [BitVec.getLsbD_xor]
    rw [Bool.xor_assoc, Bool.xor_left_comm (y.getLsbD i), ← Bool.xor_assoc]

theorem boundary_odd (t : Bool) : ∀ x ∈ Sharing.core t, oddMask x = true := by
  have h : (Sharing.core t).all oddMask = true := by
    cases t <;> decide +kernel
  exact List.all_eq_true.mp h

def distinct : SetList → SetList
  | [] => []
  | x::xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem_distinct {x : Mask} {L : SetList} : x ∈ distinct L ↔ x ∈ L := by
  induction L with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split
    · rename_i m
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ m) id⟩
    · simp [ih]

theorem distinct_nodup (L : SetList) : (distinct L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => by simp_all [mem_distinct],ih⟩

def needed (B : SetList) (gs : List Gate) :=
  distinct ((wires gs).filter fun x => !oddMask x && x != 0 && !(Sharing.pairs B).contains x)

def spend (t : Bool) (gs : List Gate) :=
  let B := Sharing.core t
  (needed B gs).length + hh B oddMask gs

def ShortSystem (t : Bool) (S : SetList) :=
  (∀ u ∈ S, oddMask u = false) ∧ Determines (Sharing.core t) S

theorem circuit_cover {t : Bool} {gs : List Gate} (hw : wellFormed gs = true)
    (out : Sharing.core t ⊆ wires gs) :
    ∃ S, S.length ≤ spend t gs ∧ ShortSystem t S := by
  let B := Sharing.core t
  have need (x : Mask) : x ∈ needed B gs ↔ x ∈ wires gs ∧
      (oddMask x = false ∧ x ≠ 0) ∧ x ∉ Sharing.pairs B := by
    simp [needed,mem_distinct,List.mem_filter]
  refine presentation (Q := needed B gs) hw odd_additive (boundary_odd t)
    (by simp [Sharing.core]) out (fun {x} m => ((need x).mp m).1)
    (fun x m => ((need x).mp m).2.1.1) ?_
  intro x m even
  by_cases z : x = 0
  · exact Or.inl z
  by_cases p : x ∈ Sharing.pairs B
  · obtain ⟨b,hb,s⟩ := List.mem_flatMap.mp p
    obtain ⟨c,hc,e⟩ := List.mem_map.mp s
    exact .inr (.inr ⟨b,hb,c,hc,e.symm⟩)
  exact .inr (.inl ((need _).mpr ⟨m,⟨even,z⟩,p⟩))

theorem forward_cover {gs : List Gate} (hc : Computes gs) :
    ∃ S, S.length ≤ spend false gs ∧ ShortSystem false S := by
  apply circuit_cover hc.1
  intro x hx
  change x ∈ inputs ++ outputs at hx
  rcases List.mem_append.mp hx with i|m
  · exact List.mem_append.mpr (.inr i)
  · exact hc.2 x m

/-- Explicit remaining proof obligation. This is the finite-dimensional
reduction described in SIX.md. It is not postulated as an axiom. -/
def Reduction (t : Bool) := ∀ S, ShortSystem t S → S.length ≤ 5 →
  if t then Slots.TransposeCandidate else Slots.ForwardCandidate

theorem circuit_six {t : Bool} {gs : List Gate} (reduce : Reduction t)
    (hw : wellFormed gs = true) (out : Sharing.core t ⊆ wires gs) :
    6 ≤ spend t gs := by
  obtain ⟨S,n,sys⟩ := circuit_cover hw out
  cases t
  · exact Slots.forward_six (fun h => reduce S sys (Nat.le_trans n h))
  · exact Slots.transpose_six (fun h => reduce S sys (Nat.le_trans n h))

#print axioms MC.Short.circuit_cover
#print axioms MC.Short.forward_cover
#print axioms MC.Short.circuit_six
end MC.Short
