import MoreDisjoint
import StageNext
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

theorem tight025 (p : Valid F) (h : affected F ⊆ [0,2,5]) : 78 ≤ F.length := by
  have a := bound025 p h
  have n : Multi.involved 0 = activePair 0 1 := by rw [Multi.pair_eq]
  have x := Multi.adjacent (i:=0) p (by decide)
  rw [n,show Multi.requirement 0=25 by decide] at x
  have t := Bundle.Stage.clean3467 (validPlan p)
  simp only [show (plan F).root = F from rfl] at t
  apply Nat.le_of_not_gt
  intro k
  by_cases z : ∃ g ∈ F, activePair 0 1 g ∧ active 5 g
  · obtain ⟨g,m,x,y⟩ := z
    have q := Multi.extra05 p g m (n.symm ▸ x) y
    rw [n] at q
    omega
  have q := disjoint05 p h (fun g m a b => z ⟨g,m,a,b⟩)
  have r := Bundle.Stage.tight3467 (validPlan p) (by
    simp only [show (plan F).root = F from rfl];omega)
  simp only [show (plan F).root = F from rfl] at r
  omega

theorem tight026 (p : Valid F) (h : affected F ⊆ [0,2,6]) : 78 ≤ F.length := by
  have a := bound026 p h
  have n : Multi.involved 0 = activePair 0 1 := by rw [Multi.pair_eq]
  have x := Multi.adjacent (i:=0) p (by decide)
  rw [n,show Multi.requirement 0=25 by decide] at x
  have t := Bundle.Stage.clean3457 (validPlan p)
  simp only [show (plan F).root = F from rfl] at t
  apply Nat.le_of_not_gt
  intro k
  by_cases z : ∃ g ∈ F, activePair 0 1 g ∧ active 6 g
  · obtain ⟨g,m,x,y⟩ := z
    have q := Multi.extra06 p g m (n.symm ▸ x) y
    rw [n] at q
    omega
  have q := disjoint06 p h (fun g m a b => z ⟨g,m,a,b⟩)
  have r := Bundle.Stage.tight3457 (validPlan p) (by
    simp only [show (plan F).root = F from rfl];omega)
  simp only [show (plan F).root = F from rfl] at r
  omega
end
end MC.Cut.Strip.Fold.Triad.Physical
