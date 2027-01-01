import CutPrices
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
def complement (B : Nat → Bool) (r : Nat) := !B r

theorem upperForced (p : Minimum F) (B : Nat → Bool) {d : Rate}
    (q : ∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size P))
    (v : Bundle.Valid P) (e : P.root = F) :
    F.length + forced F B ≤ Bundle.totalCost P + regional B d := by
  have a := cutBound p v e (complement B)
  have b := regionalSplit B (fun r => amountIn r (Bundle.size P))
  rw [Trail.account] at b
  have c := regionalBudget q B
  have z : F.length ≤ Bundle.totalCost P := by
    have t := cutBound p v e (fun _ => true)
    have eq : outside F (fun _ => true) = F.filter (fun g => (stage F).contains (val g)) := by
      apply List.filter_congr;intro g _
      simp [wanted,reaches]
    simp only [regional,show blocks.filter (fun _ => true) = blocks by decide,Trail.account,alone,eq] at t
    unfold Bundle.totalCost kept;rw [e];omega
  rw [forced]
  unfold Bundle.totalCost at z ⊢
  rw [e] at z ⊢
  unfold alone complement at a
  omega

theorem sharpForced (p : Least F) (B : Nat → Bool) {d : Rate}
    (q : ∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size P))
    (v : Bundle.Valid P) (e : P.root = F) (t : coupled F (complement B)) :
    F.length + forced F B < Bundle.totalCost P + regional B d := by
  have a := cutStrict p v e (complement B) t
  have b := regionalSplit B (fun r => amountIn r (Bundle.size P))
  rw [Trail.account] at b
  have c := regionalBudget q B
  have z : F.length < Bundle.totalCost P := by
    have s : coupled F (fun _ => true) := by
      obtain ⟨r,j,_,k⟩ := t;exact ⟨r,j,rfl,k⟩
    have y := cutStrict p v e _ s
    have eq : outside F (fun _ => true) = F.filter (fun g => (stage F).contains (val g)) := by
      apply List.filter_congr;intro g _
      simp [wanted,reaches]
    simp only [regional,show blocks.filter (fun _ => true) = blocks by decide,Trail.account,alone,eq] at y
    unfold Bundle.totalCost kept;rw [e];omega
  rw [forced]
  unfold Bundle.totalCost at z ⊢
  rw [e] at z ⊢
  unfold alone complement at a
  omega

theorem forceAccount (p : Least F) (B : Nat → Bool) {d : Rate}
    (q : ∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size P))
    (v : Bundle.Valid P) (e : P.root = F) :
    forced F B + overlapTax F (complement B) = Routes.repeats F := by
  have a := cutBound ⟨p.valid.ok,p.shortest⟩ v e (complement B)
  have b := regionalBudget q (complement B)
  have x := regionalSplit B (fun r => amountIn r (Routes.size F))
  rw [Trail.account] at x
  have z := Routes.balance F
  rw [allUsed p,routedCost] at z
  have h : (outside F (complement B)).length ≤ F.length := List.length_filter_le _ _
  have y : (outside F (complement B)).length ≤ load F B + kept F := by
    rw [forcedCount p.valid B]
    exact Nat.le_add_right _ _
  change load F B + load F (complement B) = _ at x
  change load F B + kept F - (outside F (complement B)).length +
    (load F (complement B) - alone F (complement B)) = _
  unfold alone at a ⊢
  omega
end
end MC.Cut.Strip.Fold.Triad.Core
