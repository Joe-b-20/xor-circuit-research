import PathTime
import SpareFlow
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Dual MC.Footprint MC.Ports
open MC.Reverse (primary)
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

variable {T : List (Nib × Mask)}

def pureInputs (T : List (Nib × Mask)) :=
  (T.filter touching1or2).filter fun a => !(primary (col 2)).contains a.2

def pastRows (T : List (Nib × Mask)) :=
  (T.filter touching1or2).filter fun a => (primary (col 2)).contains a.2

def codeBit (x : Mask) : Nib :=
  if x = row 2 then 1 else if x = row 10 then 2 else if x = row 18 then 4 else 8

theorem elems (T : List (Nib × Mask)) :
    (pureInputs T).length + (pastRows T).length = (T.filter touching1or2).length := by
  unfold pureInputs pastRows
  generalize T.filter touching1or2 = Z
  induction Z with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons,List.filter_cons]
    cases v : (primary (col 2)).contains a.2 <;>
      simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

theorem pureIn (w : ∀ a ∈ T, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0) :
    ∀ a ∈ pureInputs T, a.2 ∈ inputs := by
  intro a m
  obtain ⟨u,v⟩ := List.mem_filter.mp m
  obtain ⟨h,q⟩ := List.mem_filter.mp u
  have f : a.2 ∉ primary (col 2) := by simpa using v
  exact (w _ h).resolve_right (fun e => bne_iff_ne.mp q (e.resolve_left f))

theorem pastMem (m : x ∈ T.map Prod.snd) (c : x ∈ primary (col 2)) :
    codeBit x ∈ (pastRows T).map (fun a => codeBit a.2) := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  have t := List.all_eq_true.mp (show (primary (col 2)).all fun x => x &&& in12 != 0 by native_decide) _ c
  exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h,t⟩,List.contains_iff_mem.mpr c⟩,rfl⟩

theorem hitExists (n : hit x T ≠ 0) : x ∈ T.map Prod.snd := by
  apply Classical.byContradiction;intro v
  apply n
  exact Exterior.observe_none fun a m e => v (List.mem_map.mpr ⟨a,m,beq_iff_eq.mp e⟩)

theorem readHead (a : Nib × Mask) (L : List (Nib × Mask)) (i : Nat) :
    reads (atBit (a::L) i) = (if a.2.getLsbD i then a.1 else 0) ^^^ reads (atBit L i) := by
  unfold atBit
  rw [List.filter_cons];split
  · rfl
  rw [Exterior.zeros]

def contribute (T : List (Nib × Mask)) (v : Nib) :=
  (if v &&& 1 = 0 then 0 else hit (row 2) T) ^^^
  (if v &&& 2 = 0 then 0 else hit (row 10) T) ^^^
  (if v &&& 4 = 0 then 0 else hit (row 18) T) ^^^
  (if v &&& 8 = 0 then 0 else hit (row 26) T)

theorem stepContribution (a : Nib × Mask) (L : List (Nib × Mask)) (v : Nib) :
    contribute (a::L) v =
      (if codeBit a.2 &&& v = 0 ∨ a.2 ∉ primary (col 2) then 0 else a.1) ^^^ contribute L v := by
  obtain ⟨s,x⟩ := a
  simp only [contribute,hit,Exterior.observe,codeBit,
    show primary (col 2) = [row 2,row 10,row 18,row 26] by rfl,
    List.mem_cons,List.not_mem_nil,or_false]
  have dis : row 2 ≠ row 10 ∧ row 2 ≠ row 18 ∧ row 2 ≠ row 26 ∧
      row 10 ≠ row 18 ∧ row 10 ≠ row 26 ∧ row 18 ≠ row 26 := by native_decide
  generalize row 2 = a at *
  generalize row 10 = b at *
  generalize row 18 = c at *
  generalize row 26 = d at *
  unfold Nib Mask at *
  bv_decide

theorem splitSignature (i : Nat) (m : i ∈ axes8) (T : List (Nib × Mask)) :
    reads (atBit T i) = reads (atBit (pureInputs T) i) ^^^ contribute T (columnSig i) := by
  have u (x : Mask) (c : x ∈ primary (col 2)) :
      (codeBit x &&& columnSig i = 0 ↔ x.getLsbD i = false) := by
    have t : axes8.all (fun j => (primary (col 2)).all (fun y =>
        decide (codeBit y &&& columnSig j = 0 ↔ y.getLsbD j = false))) := by native_decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t _ m) _ c)
  induction T with
  | nil => simp [pureInputs,contribute,hit,Exterior.observe,atBit,reads]
  | cons a T ih =>
    have ht : a.2.getLsbD i → touching1or2 a := by
      intro z;apply bne_iff_ne.mpr;intro e
      have g := congrArg (fun x : Mask => x.getLsbD i) e
      have b := List.all_eq_true.mp (show axes8.all (fun j => in12.getLsbD j) by native_decide) _ m
      simp [b,z] at g
    rw [readHead,ih,stepContribution]
    by_cases c : a.2 ∈ primary (col 2)
    · have r : pureInputs (a::T) = pureInputs T := by
        unfold pureInputs;rw [List.filter_cons];split <;> simp [c]
      rw [r]
      simp only [c,not_true_eq_false,or_false,u a.2 c]
      cases z : a.2.getLsbD i <;> simp only [Bool.false_eq_true,if_true,if_false] <;> bv_decide
    have k : pureInputs (a::T) = if touching1or2 a then a::pureInputs T else pureInputs T := by
      unfold pureInputs;rw [List.filter_cons];split <;> simp [c]
    rw [k,if_pos (Or.inr c)]
    by_cases q : touching1or2 a
    · rw [if_pos q,readHead];bv_decide
    rw [if_neg q,if_neg (fun e => q (ht e))];bv_decide
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
