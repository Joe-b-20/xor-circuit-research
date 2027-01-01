import BridgePrice
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

/-- A connected component of genuine interblock sharing cannot meet
    another such component across an empty cut when the net gain is one. -/
def ConnectedSharing (F : List Gate) :=
  ∀ B, coupled F B → coupled F (complement B) → 0 < bridges F B

theorem twoSides (p : Least F) (B : Nat → Bool) {d : Rate}
    (q : ∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size P))
    (v : Bundle.Valid P) (e : P.root = F)
    (y : routedCost F = Bundle.totalCost P + (blocks.map d).sum)
    (a : coupled F B) (b : coupled F (complement B)) :
    F.length + 2 ≤ Bundle.totalCost P + bridges F B ∧
    (F.length + 2 = Bundle.totalCost P + bridges F B →
      forced F B + F.length + 1 = Bundle.totalCost P + regional B d ∧
      forced F (complement B) + F.length + 1 = Bundle.totalCost P + regional (complement B) d) := by
  have u := splitAll p B
  have w := Routes.balance F
  rw [allUsed p] at w
  have z : regional B d + regional (complement B) d = (blocks.map d).sum := regionalSplit _ _
  have c : coupled F (complement (complement B)) := by
    rw [show complement (complement B) = B by funext i;simp [complement]]
    exact a
  have s := sharpForced p B q v e b
  have t := sharpForced p _ q v e c
  omega

/-- If the same-stage optimum exceeds physical length by just one gate,
    the interacting blocks form one component. Each single crossing is
    supported in both windows, with exact accounting on each side. -/
theorem oneGain (p : Least F)
    (minCost : ∃ P : Bundle.Plan, P.root = F ∧ Bundle.Valid P ∧ Bundle.totalCost P = F.length + 1 ∧
      ∀ Q : Bundle.Plan, Q.root = F → Bundle.Valid Q → Bundle.totalCost P ≤ Bundle.totalCost Q) :
    ConnectedSharing F ∧ ∃ d : Rate, (∀ r, ExactSaving F r (d r)) ∧
      ∀ B, bridges F B = 1 → forced F B = regional B d ∧
        forced F (complement B) = regional (complement B) d := by
  obtain ⟨P,a,v,k,m⟩ := minCost
  obtain ⟨d,Q,h,e,w,y,n,q⟩ := regionMinimum p.valid
  have r := m Q e w
  have s := n P a v
  constructor
  · intro B x z
    have := (twoSides p B q w e y x z).1
    omega
  refine ⟨d,h,?_⟩
  intro B t
  have eq : bridges F (complement B) = 1 := by
    have u := splitAll p B
    have j := splitAll p (complement B)
    rw [show complement (complement B) = B by funext i;simp [complement]] at j
    omega
  have z := (twoSides p B q w e y (coupledOfBridge (by omega))
    (coupledOfBridge (by omega))).2 (by omega)
  omega

theorem connected87 (p : Least F) (n : F.length = 87)
    (v : Bundle.Valid P) (e : P.root = F) (k : Bundle.totalCost P = 88) :
    ConnectedSharing F :=
  (oneGain p ⟨P,e,v,by omega,fun Q _ u => k.symm ▸ Bundle.cost88 u⟩).1
#print axioms connected87
end
end MC.Cut.Strip.Fold.Triad.Core
