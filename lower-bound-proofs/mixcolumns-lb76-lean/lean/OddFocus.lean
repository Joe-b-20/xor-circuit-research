import KeyShift
import KeyFan
import EvenCharge
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Triple (act)
open MC.Dual
open TwoHoles (in12 sumsContains)
open MC.Innovations (sums)
open TwoGap TwoGap.Shear
open Seventh (highOnly)
variable {K : Mask}

private def evenHigh (F : List Gate) :=
  (F.filter highOnly).filter fun g => !odd (val g)

private theorem evenHighSize (F : List Gate) : (evenHigh F).length = (Shear.evens F).length := by
  unfold Shear.evens Shear.labels
  rw [List.filter_map,List.length_map]
  rfl

private theorem evenSpan12 (p : Valid F) (f : focus F K)
    (h : ∀ x ∈ wires F, act x → odd x = false)
    (k : odd K) (m : x ∈ wires F) :
    ¬quiet x → odd x = false → cut12 x ∈ sums ((evenHigh F).map (cut12 ∘ val)) := by
  apply ancestors (P := fun y => ¬quiet y → odd y = false →
    cut12 y ∈ sums ((evenHigh F).map (cut12 ∘ val))) p.ok.1 _ _ m
  · intro y j _ u _
    have s : inputs.all (fun x => quiet x || cut12 x == 0) := by native_decide
    have v := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp s _ j)).resolve_left u
    rw [beq_iff_eq.mp v]
    exact Innovations.zero _
  intro g mg a b q o
  by_cases inc : incoming g
  · obtain ⟨e,t,n⟩ := edgeData inc
    have eq : edge g &&& in12 = 0 := by
      apply Classical.byContradiction
      intro ne
      have v := f _ (List.mem_filter.mpr ⟨mg,inc⟩) ne
      rw [←v,oddKey,o] at k
      contradiction
    have same : cut12 (val g) = cut12 (tail g) := by
      rw [←t] at eq
      unfold cut12
      bv_decide
    have r : odd (tail g) = false := by rw [←oddKey,←e,oddKey,o]
    rw [same]
    unfold tail at n r ⊢
    split at n <;> rename_i s
    · rw [if_pos s] at r ⊢;exact b n r
    rw [if_neg s] at r ⊢;exact a n r
  have c : charged g := by simp [charged,q,inc]
  by_cases u : act (val g)
  · obtain ⟨l,r⟩ := (show ¬quiet g.1 ∧ ¬quiet g.2 by simpa [incoming,q] using inc)
    have d : odd g.1 = odd g.2 := by
      unfold odd Shear.parity nib val at o
      unfold odd Shear.parity nib
      bv_decide
    have actP : act g.1 ∨ act g.2 := by
      simp only [act,stripe,bne_iff_ne,val] at u ⊢
      bv_decide
    have le : odd g.1 = false := by
      rcases actP with v|v
      · exact h _ (Flow.parents p mg).1 v
      exact d.trans (h _ (Flow.parents p mg).2 v)
    rw [show cut12 (val g) = cut12 g.1 ^^^ cut12 g.2 by unfold cut12 val;bv_decide]
    exact Innovations.add (a l le) (b r (d.symm.trans le))
  have test : highOnly g ↔ charged g ∧ ¬act (val g) := by
    simp only [charged,incoming,highOnly,Code.mix,Seventh.litQuiet]
    grind only
  have eg : g ∈ evenHigh F := List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mg,test.mpr ⟨c,u⟩⟩,by simp [o]⟩
  exact sumsContains (List.mem_map.mpr ⟨_,eg,rfl⟩)

/-- An odd focus cannot transfer any entering coordinate directly to an
    even wire. Seven independent low coordinates therefore require at least
    seven even high-only gates in addition to the four odd outputs. -/
theorem oddFocus (p : Valid F) (f : focus F K)
    (h : ∀ x ∈ wires F, act x → odd x = false)
    (k : odd K) : 11 ≤ (F.filter highOnly).length := by
  let sel := primary (col 1) ++ (primary (col 3)).take 3
  have tab : sel.length = 7 ∧ sel ⊆ outputs ∧ sel.all act = true ∧
      (sums (sel.map cut12)).Nodup := by unfold sel; native_decide
  obtain ⟨n,w,a,nd⟩ := tab
  have incl : sums (sel.map cut12) ⊆ sums ((evenHigh F).map (cut12 ∘ val)) := by
    apply Innovations.included
    intro y j
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp j
    have v := p.ok.2 _ (w m)
    have u := List.all_eq_true.mp a _ m
    exact evenSpan12 p f h k v (by simp [quiet,u]) (h _ v u)
  have bound := Sharing.length_le nd (fun _ m => incl m)
  rw [Innovations.sumsize,Innovations.sumsize,List.length_map,List.length_map,n,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2),evenHighSize] at bound
  have := Shear.extra p
  omega

#print axioms oddFocus
end MC.Cut.Strip.Fold.Triad.Exterior
