import MarkTable
import SlotFlow
namespace MC.Mark
open MC.Short MC.Sharing MC.Innovations
attribute [local irreducible] MC.Innovations.lab MC.Short.oddMask unary
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def links (t : Bool) : Word → Word
  | [] => []
  | x::xs => xs.map (fun y => lab t (x ^^^ y)) ++ links t xs

def amount : Nat → Nat
  | 0 => 0
  | n+1 => n + amount n

theorem pairsLen (t : Bool) (S : Word) : (links t S).length = amount S.length := by
  induction S with
  | nil => rfl
  | cons _ _ ih => rw [links,List.length_append,List.length_map,ih,List.length_cons,amount]

theorem pairMem (t : Bool) (S : Word) (x y : Mask) (a : x ∈ S) (b : y ∈ S) :
    lab t (x ^^^ y) ∈ links t S ∨ lab t (x ^^^ y) = 0 := by
  induction S with
  | nil => simp at a
  | cons z S ih =>
    rw [links,List.mem_append]
    rcases List.mem_cons.mp a with rfl|p <;> rcases List.mem_cons.mp b with rfl|q
    · exact .inr (by rw [BitVec.xor_self];exact (pairZero t).2)
    · exact .inl (.inl (List.mem_map.mpr ⟨y,q,rfl⟩))
    · exact .inl (.inl (List.mem_map.mpr ⟨x,p,congrArg _ (BitVec.xor_comm _ _)⟩))
    exact (ih p q).imp Or.inr id

theorem sizeBound {t : Bool} {S : Word} (h : ShortSystem t S) :
    width t ≤ limit t * S.length + amount S.length := by
  have a := slotRank h (S.flatMap (unary t) ++ links t S) (by
    intro x hx y hy m
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_,m,locate t hx hy⟩))) (by
    intro x m y n
    exact (pairMem t S x y m n).imp (fun p => List.mem_append.mpr (.inr p)) id)
  have k : (S.flatMap (unary t)).length ≤ limit t * S.length := by
    clear a h
    induction S with
    | nil => simp
    | cons v S ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have := cap t v
      omega
  rw [List.length_append,pairsLen] at a
  omega

def minimum (t : Bool) := if t then 2 else 3

theorem minimumSlots {t : Bool} {S : Word} (h : ShortSystem t S) : minimum t ≤ S.length := by
  have a := sizeBound h
  have test : ∀ j ∈ List.range (minimum t), limit t * j + amount j < width t := by
    cases t <;> decide +kernel
  exact Nat.le_of_not_lt fun k => (Nat.not_lt_of_le a) (test _ (List.mem_range.mpr k))

theorem spending {t : Bool} {gs : List Gate} (w : wellFormed gs) (o : core t ⊆ wires gs) :
    minimum t ≤ spend t gs := by
  obtain ⟨S,l,h⟩ := circuit_cover w o
  exact Nat.le_trans (minimumSlots h) l

#print axioms MC.Mark.sizeBound
#print axioms MC.Mark.spending
end MC.Mark
