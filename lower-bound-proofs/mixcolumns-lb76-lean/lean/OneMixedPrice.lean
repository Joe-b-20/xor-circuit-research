import OddLiftSide
import FreeContact
import TriangleFive

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Footprint Routes
open Triple (act quiet face)
open MC.Side.Optimal (low Opt)
open Seventh (highOnly)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x y : Mask} {i j : Nat} {a : Nib}

private def pool (H : List MC.Side.Val) := MC.Side.base ++ MC.Side.targets ++ H
private def heights (H : List MC.Side.Val) (a : Nib) :=
  ((pool H).filter (fun x => low x == a)).map (fun x => x.extractLsb' 4 4)

/-- In an optimal family, the heights available over a single nonzero
    low label never span all required high directions. -/
private theorem tableInfo :
    MC.Side.Optimal.table.all (fun H =>
      (pool H).all (fun v => low v == 0 || !MC.Side.OddLift.odd v) &&
      decide (∀ a : Nib, a ≠ 0 → ¬ ([3,6,12] : List Nib) ⊆ nibSums (heights H a))) := by
  native_decide

private theorem simpleSix (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (s : Triple.Pair i j) (nz : a ≠ 0)
    (same : ∀ x ∈ wires F, nib i x ≠ 0 → nib j x ≠ 0 → nib i x = a) :
    6 ≤ (F.filter (own j)).length := by
  apply Nat.le_of_not_gt
  intro small
  have tri : ∀ g ∈ F, nib i (val g) ≠ 0 → nib i g.1 ≠ 0 → nib i g.2 ≠ 0 →
      nib j (val g) = 0 ∧ nib j g.1 = 0 ∧ nib j g.2 = 0 := by
    intro g m u v w
    obtain ⟨b,c⟩ := Flow.parents p m
    have q : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
    have t := same _ q u
    have l := same _ b v
    have r := same _ c w
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    bv_decide
  have rev : Triple.Pair j i := s.symm.imp And.symm And.symm
  have cap : (P F i j).length ≤ 5 := by
    rw [P,List.length_map]
    have := pureLeOwn s F
    omega
  obtain ⟨H,m,e⟩ := MC.Side.Optimal.optimal cap (triangleReach p rev tri)
  have seen (x : Mask) (u : x ∈ wires F) (z : nib j x = 0) : face i x ∈ pool H :=
    (e.append_left (MC.Side.base ++ MC.Side.targets)).mem_iff.mp (pureSet p s u z)
  obtain ⟨even,no⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tableInfo H m)
  have par (x : Mask) (u : x ∈ wires F) (v : nib i x ≠ 0) (z : nib j x = 0) :
      odd x = false := by
    have k := List.all_eq_true.mp even _ (seen x u z)
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at k
    unfold low MC.Side.OddLift.odd face at k
    unfold odd parity
    bv_decide
  have source (x : Mask) (u : x ∈ wires F) (v : nib i x = a) (z : nib j x = 0) :
      nib 7 x ∈ nibSums (heights H a) := by
    apply nibIncl
    apply List.mem_map.mpr
    refine ⟨face i x,List.mem_filter.mpr ⟨seen x u z,beq_iff_eq.mpr ?_⟩,?_⟩
    · unfold low face
      bv_decide
    unfold face
    bv_decide
  have span (x : Mask) (u : x ∈ wires F) :
      nib i x ≠ 0 → nib j x = 0 → nib 7 x ∈ nibSums (heights H a) := by
    apply ancestors (P:=fun y => nib i y ≠ 0 → nib j y = 0 →
      nib 7 y ∈ nibSums (heights H a)) p.ok.1 _ _ u
    · intro y v _ h _
      have test : inputs.all fun t => decide (nib i t ≠ 0 → nib 7 t = 0) := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
      rw [of_decide_eq_true (List.all_eq_true.mp test _ v) h]
      exact nibZero _
    intro g w l r h z
    obtain ⟨b,c⟩ := Flow.parents p w
    have q : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem w)
    by_cases eq : nib i (val g) = a
    · exact source _ q eq z
    have ev := par _ q h z
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    have sj := same _ b
    have tj := same _ c
    have zj : nib j g.1 = 0 ∧ nib j g.2 = 0 := by bv_decide
    have off (x : Mask) (w : x ∈ wires F) (a1 : nib i x = 0) (b1 : nib j x = 0)
        (o : odd x = false) : nib 7 x ∈ nibSums (heights H a) := by
      have k : act x = false := by
        simp only [act,stripe,bne_eq_false_iff_eq]
        unfold nib at a1 b1
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
      rw [noEven p d w k o]
      exact nibZero _
    have parityEq : odd g.1 = odd g.2 := by
      unfold odd parity nib val at ev
      unfold odd parity nib
      bv_decide
    rw [val,nibXor]
    apply nibAdd
    · by_cases v : nib i g.1 = 0
      · exact off _ b v zj.1 (parityEq.trans (par _ c (by bv_decide) zj.2))
      exact l v zj.1
    by_cases v : nib i g.2 = 0
    · exact off _ c v zj.2 (parityEq.symm.trans (par _ b (by bv_decide) zj.1))
    exact r v zj.2
  apply of_decide_eq_true no a nz
  have t : ([3,6,12] : List Nib) ⊆
      (outputs.filter (fun x => nib i x != 0 && nib j x == 0)).map (nib 7) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro y w
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp (t w)
  obtain ⟨b,c⟩ := List.mem_filter.mp u
  obtain ⟨v,z⟩ := Bool.and_eq_true_iff.mp c
  exact span _ (p.ok.2 _ b) (bne_iff_ne.mp v) (beq_iff_eq.mp z)

theorem twoMixedAt32 (p : Valid F) (n : (F.filter Exterior.charged).length ≤ 32) :
    2 ≤ (M F 0 3).length := by
  have pos := mixedAt32 p n
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨h,d⟩ := Exterior.only32 p n
  obtain ⟨g,r⟩ := List.length_eq_one_iff.mp (show (M F 0 3).length = 1 by omega)
  have single (x : Mask) (w : x ∈ wires F) (a : nib 0 x ≠ 0) (b : nib 3 x ≠ 0) :
      nib 0 x = nib 0 (val g) ∧ nib 3 x = nib 3 (val g) := by
    obtain ⟨k,u,_,e,v⟩ := fullMixed p (.inl ⟨rfl,rfl⟩) w a b
    rw [r] at u
    rw [List.mem_singleton.mp u] at e v
    exact ⟨e.symm,v.symm⟩
  have m : g ∈ M F 0 3 := by rw [r];simp
  obtain ⟨q,b⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
  have u := bne_iff_ne.mp (Bool.and_eq_true_iff.mp q).2
  have v := bne_iff_ne.mp b
  have := simpleSix p (by omega) (.inl ⟨rfl,rfl⟩) u (fun _ w a b => (single _ w a b).1)
  have := simpleSix p (by omega) (.inr ⟨rfl,rfl⟩) v (fun _ w a b => (single _ w b a).2)
  have := size F (show Triple.Pair 0 3 from .inl ⟨rfl,rfl⟩)
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
