import Iterate
namespace MC.Peel
open MC.Footprint
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
variable {F : List Gate}

def four (i : Nat) := triple i ||| stripe (i+3)
def suffix2 (i : Nat) := stripe (i+3) ||| stripe (i+4)

def dropOK (A C D : Mask) (U : List Mask) :=
  decide (C &&& D = D) && U.all outputs.contains &&
  U.all (fun x => decide (x &&& A ≠ 0 ∧ x &&& D = 0)) &&
  independent (U.map (projection C))
def addOK (A B C : Mask) (T : List Mask) :=
  inputs.all (fun x => decide (x &&& B ≠ 0 → x &&& C = 0)) &&
  T.all outputs.contains && decide (T.map (Fringe.key B)).Nodup &&
  T.all (fun x => decide (x &&& A = 0 ∧ x &&& B ≠ 0 ∧ x &&& B ∉ inputs.map (Fringe.key B)))

theorem dropStep {A C D : Mask} {n : Nat} {U : List Mask} (p : Computes F)
    (r : Reserve F A C n) (h : dropOK A C D U) : Reserve F A D (n + U.length) := by
  simp only [dropOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  exact r.reduce a (fun {x} m => p.2 x (b _ m)) c d

theorem addStep {A B C : Mask} {n : Nat} {T : List Mask} (p : Computes F)
    (r : Reserve F A C n) (h : addOK A B C T) : Reserve F (A ||| B) C (n + T.length) := by
  simp only [addOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  exact r.extend p a (fun {_} m => b _ m) c d

private def test4 (i : Nat) :=
  let A := pair i
  let C := suffix2 i
  let B := stripe (i+2)
  let D := stripe (i+4)
  let U := rows (i+3)
  let T := rows (i+4)
  [0,1,2,3,4,5,6].contains i &&
  inputs.all (fun x => decide (x &&& A ≠ 0 → x &&& ~~~A = 0)) &&
  dropOK A (~~~A) C (before i) && addOK A B C U &&
  dropOK (triple i) C D U && addOK (triple i) (stripe (i+3)) D T &&
  dropOK (four i) D 0 T

private theorem fourChecks : [0,1,2].all test4 := by native_decide

theorem fours (p : Computes F) (i : Nat) (m : i ∈ [0,1,2]) :
    34 + (before i).length ≤ (F.filter (active (four i))).length := by
  have h := List.all_eq_true.mp fourChecks i m
  simp only [test4,Bool.and_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
  have r := startReserve (C:= ~~~(pair i)) p (first18 p a)
    (fun _ l => of_decide_eq_true (List.all_eq_true.mp b _ l))
  have v := dropStep p (addStep p (dropStep p (addStep p (dropStep p r c) d) e) f) g
  have t := v.bound
  rw [show (rows (i+3)).length = 4 from rfl,show (rows (i+4)).length = 4 from rfl] at t
  unfold four triple;omega

theorem support2345 (p : Computes F) :
    44 ≤ (F.filter (active (four 2))).length := fours p 2 (by decide)

#print axioms support2345
end MC.Peel
