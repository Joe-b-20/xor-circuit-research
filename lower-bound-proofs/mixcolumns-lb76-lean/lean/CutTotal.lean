import CutColumn
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
def count (Q : Nat → List Gate) := (positions.map fun j => (Q j).length).sum
def Supplies (I : Word) (Q : Nat → List Gate) : Prop :=
  ∀ j ∈ positions, containsAll I (Q j) ∧ primary (col j) ⊆ (Q j).map val ++ I

theorem rotate (a b : Nat → Nat) :
    (positions.map fun j => a j + b (prev j)).sum =
    (positions.map fun i => a i + b i).sum := by
    rw [show positions = [0,1,2,3,4,5,6,7] by decide]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [show prev 0 = 7 by decide,show prev 1 = 0 by decide,show prev 2 = 1 by decide,
      show prev 3 = 2 by decide,show prev 4 = 3 by decide,show prev 5 = 4 by decide,
      show prev 6 = 5 by decide,show prev 7 = 6 by decide]
    omega
theorem fees (I : Word) : (positions.map (leftFee I)).sum ≤ total I := by
  have v : (positions.map (leftFee I)).sum =
      (positions.map fun i => rate false false (book i I) + rate false true (book i I)).sum := by
    exact rotate (fun i => rate false false (book i I)) (fun i => rate false true (book i I))
  rw [v,total]
  generalize positions = s
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,Nat.le_refl]
  | cons x s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (sumRate _ false) ih

theorem split89 {I : Word} {Q : Nat → List Gate} (pure : ∀ x ∈ I, Pure x)
    (ok : Supplies I Q) : 89 ≤ total I + count Q := by
  have a := sumTwo positions needed (leftFee I) (fun j => (Q j).length + 4)
    (fun j h => by
      have v := column h pure (ok j h).1 (ok j h).2
      exact (Nat.add_assoc _ _ _) ▸ v)
  have n : (positions.map needed).sum = 121 := by native_decide
  have k : (positions.map fun j => (Q j).length + 4).sum = count Q + 32 := by
    unfold count
    rw [show positions = [0,1,2,3,4,5,6,7] by decide]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  have b := fees I;omega

theorem pureInputs : ∀ x ∈ inputs, Pure x := by
  have all : inputs.all (fun x => positions.all (fun i => nib i x == 0 || (x &&& stripe i) == x)) := by native_decide
  intro x m i s a
  have v := List.all_eq_true.mp (List.all_eq_true.mp all _ m) _ s
  exact beq_iff_eq.mp ((Bool.or_eq_true_iff.mp v).resolve_left fun e => a (beq_iff_eq.mp e))
theorem pure89 {G : List Gate} {Q : Nat → List Gate}
    (wf : containsAll inputs G) (localG : ∀ x ∈ G.map val, Pure x)
    (ok : Supplies (wires G) Q) : 89 ≤ G.length + count Q := by
  have a := split89 (I:=wires G) (fun _ m => (List.mem_append.mp m).elim
    (localG _) (pureInputs _)) ok
  have b := prefixCost wf localG;omega
#print axioms MC.Cut.pure89
end MC.Cut
