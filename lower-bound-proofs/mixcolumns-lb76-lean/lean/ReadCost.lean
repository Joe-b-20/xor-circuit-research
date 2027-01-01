import ReadCoverage
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

/-- The signature that must be supplied by inputs after removing all
contributions from earlier column-2 outputs. -/
def directSig (L : List (Nib × Mask)) (i : Nat) :=
  reads (atBit L i) ^^^ contribute L (columnSig i)

theorem directSig_eq (L : List (Nib × Mask)) (i : Nat) (mi : i ∈ axes8) :
    directSig L i = reads (atBit (pureInputs L) i) := by
  rw [directSig,splitSignature i mi L];bv_decide

def readMisses (L : List (Nib × Mask)) (U : List Nib) :=
  axes8.filter fun i => !U.contains (directSig L i)

theorem coveredReadLower (cov : ∀ i ∈ axes8, ∃ a ∈ atBit (pureInputs L) i, a.2.getLsbD i)
    (h : L.map Prod.fst ⊆ U) :
    8 + (readMisses L U).length ≤ countOn (pureInputs L) axes8 := by
  let f := fun i => !U.contains (directSig L i)
  have a (i : Nat) (m : i ∈ axes8) :
      1 + (if f i then 1 else 0) ≤ (atBit (pureInputs L) i).length := by
    obtain ⟨u,k,_⟩ := cov i m
    match j : atBit (pureInputs L) i with
    | [] => simp [j] at k
    | [v] =>
      have b : v ∈ atBit (pureInputs L) i := by simp [j]
      have hv := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp b).1).1).1
      have s : directSig L i ∈ U := by
        rw [directSig_eq _ _ m,j,reads,reads,Exterior.zerosR]
        exact h (List.mem_map_of_mem hv)
      simp [f,s]
    | _::_::_ => simp only [List.length_cons];split <;> omega
  have cost (I : List Nat) (b : I ⊆ axes8) :
      I.length + (I.filter f).length ≤ countOn (pureInputs L) I := by
    unfold countOn
    induction I with
    | nil => simp
    | cons i I ih =>
      obtain ⟨m,n⟩ := List.cons_subset.mp b
      have := ih n;have ai := a i m
      rw [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons]
      split <;> split at ai <;> first | contradiction | simp only [List.length_cons] <;> omega | omega
  exact cost axes8 (List.Subset.refl _)

theorem directReadLower (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = Exterior.labels F) (h : L.map Prod.fst ⊆ U) :
    8 + (readMisses L U).length ≤ countOn (pureInputs L) axes8 := by
  exact coveredReadLower (forcedLabelBit p out eq) h

/-- All eight coordinates need an input. A missing direct signature needs
at least one extra input. Re-entering a past row costs a separate edge. -/
theorem readMissBudget (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (z : (F.filter aux2).length = 0) (eq : L.map Prod.snd = Exterior.labels F)
    (h : L.map Prod.fst ⊆ U) :
    15 + (readMisses L U).length + (pastRows L).length ≤
      (F.filter Seventh.incoming).length := by
  have := directReadLower p out eq h
  have := exactReadsBudget p z eq
  omega

theorem noReadMisses (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (z : (F.filter aux2).length = 0) (eq : L.map Prod.snd = Exterior.labels F)
    (h : L.map Prod.fst ⊆ U)
    (tight : (F.filter Seventh.incoming).length ≤ 15 + (pastRows L).length)
    (i : Nat) (mi : i ∈ axes8) : directSig L i ∈ U := by
  have c := readMissBudget p out z eq h
  apply Classical.byContradiction; intro f
  have m : i ∈ readMisses L U := List.mem_filter.mpr ⟨mi,by simp [f]⟩
  have := List.length_pos_of_mem m
  omega

theorem zeroContribution (L : List (Nib × Mask)) (u : (pastRows L).length = 0)
    (v : Nib) : contribute L v = 0 := by
  have absent (x : Mask) (k : x ∈ primary (col 2)) : hit x L = 0 := by
    apply Classical.byContradiction; intro z
    have := List.length_pos_of_mem (pastMem (hitExists z) k)
    rw [List.length_map] at this
    omega
  have a := absent (row 2) (by decide)
  have b := absent (row 10) (by decide)
  have c := absent (row 18) (by decide)
  have d := absent (row 26) (by decide)
  simp [contribute,a,b,c,d]

theorem exactReadsMem (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter Seventh.incoming).length = 15) (z : (F.filter aux2).length = 0)
    (eq : L.map Prod.snd = Exterior.labels F) (i : Nat) (mi : i ∈ axes8) :
    reads (atBit L i) ∈ L.map Prod.fst := by
  have v := List.Subset.refl (L.map Prod.fst)
  have t := readMissBudget p out z eq v
  have y := noReadMisses p out z eq v (by omega) i mi
  have u : (pastRows L).length = 0 := by omega
  rwa [directSig,zeroContribution _ u,Exterior.zerosR] at y

#print axioms exactReadsMem
#print axioms readMissBudget
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
