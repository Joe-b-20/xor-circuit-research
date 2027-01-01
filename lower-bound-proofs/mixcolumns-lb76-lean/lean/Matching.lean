import BoundaryLoad
import Stable
namespace MC.Matching
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- Input i is matched with output i of the other orientation, in both directions. -/
def boundaryPairs := stop false ++ start false

theorem data :
    primary boundaryPairs = core false ∧
    side boundaryPairs = rows true ++ inputs ∧
    boundaryPairs.length = 64 ∧ boundaryPairs.Nodup ∧
    (∀ p ∈ boundaryPairs, originKey false p.1 = p.2) := by native_decide

variable {t : Bool} {gs F T : List Gate} {U V : Word} {x : Mask} {e a : Int}

theorem sides {p : Mask × Mask} (m : p ∈ boundaryPairs) :
    p.1 ∈ core false ∧ p.2 ∈ core true := by
  have i : p.1 ∈ primary boundaryPairs := List.mem_map.mpr ⟨p,m,rfl⟩
  have j : p.2 ∈ side boundaryPairs := List.mem_map.mpr ⟨p,m,rfl⟩
  rw [data.1] at i
  rw [data.2.1,List.mem_append] at j
  exact ⟨i,List.mem_append.mpr j.symm⟩

theorem readOne {u : Vector} (h : Record gs u U) (x : Mask) :
    (degreeAt gs x = 0 → u x = 0#32) ∧ (degreeAt gs x = 1 → u x ∈ U) := by
  induction h with
  | nil => simp [degreeAt,Reverse.blank]
  | @step G f L g r z ih =>
    have c : degreeAt (g :: G) x = (eqn g).count x + degreeAt G x := by
      simp [degreeAt]
    have zero : (eqn g).count x = 0 → bump g r x = 0#32 := by
      simp [eqn,List.count_cons,bump,unitV,addV]
      split <;> split <;> split <;> simp_all
    have one : (eqn g).count x = 1 → bump g r x = r := by
      simp [eqn,List.count_cons,bump,unitV,addV]
      split <;> split <;> split <;> simp_all
    constructor
    · intro i
      rw [addV,zero (by omega),ih.1 (by omega),BitVec.xor_self]
    intro i
    by_cases l : degreeAt G x = 1
    · rw [addV,zero (by omega),BitVec.zero_xor]
      exact List.mem_cons_of_mem _ (ih.2 l)
    rw [addV,one (by omega),ih.1 (by omega),BitVec.xor_zero]
    exact List.mem_cons_self

theorem byRole (gs : List Gate) (x : Mask) :
    degreeAt gs x = (uses gs).count x + (gs.map val).count x := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [degreeAt,uses,List.flatMap_cons,List.map_cons,List.count_append,eqn,
      List.count_cons,List.count_nil] at ih ⊢
    omega

theorem atBoundary (ok : Run t gs) (fr : Fresh gs) (m : x ∈ core t)
    (c : (rows t).count x + (uses gs).count x = inputs.count x + (gs.map val).count x + V.count x) :
    degreeAt gs x = 1 + V.count x := by
  have n := (endpoints t).2.2.2.2.2.2.1
  have d : (wires gs).Nodup := by
    clear ok c
    induction gs with
    | nil => exact (List.nodup_append.mp n).1
    | cons g gs ih => exact List.nodup_cons.mpr ⟨fr.1,ih fr.2⟩
  have i := d.count (a:=x)
  have j := n.count (a:=x)
  rw [if_pos (ok.2 m),wires,List.count_append] at i
  rw [if_pos m] at j
  change (inputs ++ rows t).count x = 1 at j
  rw [List.count_append] at j
  rw [byRole]
  omega

theorem pairing (h : Stable F T e a) {p : Mask × Mask} (m : p ∈ boundaryPairs) :
    0 < degreeAt F p.1 ∧ 0 < degreeAt T p.2 ∧ 3 ≤ degreeAt F p.1 + degreeAt T p.2 := by
  obtain ⟨U,V,f,_⟩ := h.history
  obtain ⟨i,j⟩ := sides m
  have x := atBoundary h.forward (freshLeast h.forward h.minimum) i (traceCount f p.1).1
  have y := atBoundary h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum)) j (traceCount f p.2).2
  by_cases c : degreeAt F p.1 = 1
  · have r : originKey false p.1 ∈ U := (readOne f.front p.1).2 c
    rw [data.2.2.2.2 _ m] at r
    have := List.count_pos_iff.mpr r
    omega
  omega

#print axioms MC.Matching.pairing
end MC.Matching
