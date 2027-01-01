import RankOnePrice
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b c f : Gate}
open Trim
theorem rootPos (p : Valid F) (n : 0 < (carriers F B M).length) :
    0 < (roots (carriers F B M)).length := by
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos n
  obtain ⟨b,z,l⟩ := smallest (fun g => g ∈ carriers F B M) (fun g => stamp F (val g)) g m
  have q : noParent (carriers F B M) b := by
    intro j d k
    have s := l j d
    have q := stampEarly p.ok.1 p.fr (mx z).1
    rcases k with e|e <;> rw [e] at s <;> omega
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨z,decide_eq_true q⟩)

/-- Tight rank one forces every non-root mixed value to be read by an
    exclusive gate, and its projection to lie outside the available pool. -/
theorem rankOneTight (p : Trim.Timely F) (w : Window B M)
    (u : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h)
    (e : (erased F B M).length + 1 = (carriers F B M).length) :
    (roots (carriers F B M)).length = 1 ∧
    (lostOnPorts F B M).length = (erased F B M).length ∧
    ∀ g ∈ carriers F B M, ¬ noParent (carriers F B M) g →
      port F B (val g) ∧ val g &&& M ∉ free F B := by
  have z := rootPos (B:=B) (M:=M) p.valid (by omega)
  obtain ⟨a,b,c,_⟩ := rankOnePrice p w u
  let D := fun k => decide (noParent (carriers F B M) k)
  have y := (List.filter_append_perm D (carriers F B M)).length_eq
  rw [List.length_append] at y
  change (roots (carriers F B M)).length + _ = _ at y
  have inc : needed F B M ⊆ (carriers F B M).filter (fun k => !D k) := by
    intro j m
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,by simp [D,noRootNeeded p.valid w m]⟩
  have eq := permOfLen (W:=needed F B M) (((gatesND p.valid.fr).filter _).filter _) inc (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro g m n
  have v : g ∈ needed F B M := eq.mem_iff.mpr (List.mem_filter.mpr ⟨m,by simp [D,n]⟩)
  exact of_decide_eq_true (List.mem_filter.mp v).2

end Spill
#print axioms Spill.rankOneTight
end
end MC.Cut.Strip.Fold.Triad.Core
