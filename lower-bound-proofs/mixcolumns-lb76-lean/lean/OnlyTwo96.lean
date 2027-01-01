import RankRise
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem onlyTwo96 (p : Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3]) (r : routedCost F ≤ 96) :
    routedCost F = 96 ∧ branchBlocks F = [2] ∧
    (∀ Q : Bundle.Plan, Q.root = F → Bundle.Valid Q → 89 ≤ Bundle.totalCost Q) ∧
    ∃ Q : Bundle.Plan, Q.root = F ∧ Bundle.Valid Q ∧ Bundle.totalCost Q = 89 ∧
      ∀ i ∈ blocks, amountIn i (Routes.size F) = guaranteed F i + amountIn i (Bundle.size Q) := by
  obtain ⟨_,m,cap⟩ := anyRouting76 p l s
  have high (Q : Bundle.Plan) (root : Q.root = F) (v : Bundle.Valid Q) : 89 ≤ Bundle.totalCost Q := by
    apply Nat.le_of_not_gt;intro z
    obtain ⟨i,j,k,_⟩ := Bundle.Stage.paidFacts v (by omega)
    rw [root] at i j k
    split at cap <;> omega
  obtain ⟨d,Q,e,h,v,a,_,w⟩ := regionMinimum p
  have b := high Q h v
  have low (r) : guaranteed F r ≤ d r := (e r).2 _ (floorIn p r)
  have bounds (L : List Nat) : (L.map (guaranteed F)).sum ≤ (L.map d).sum := by
    induction L with
    | nil => simp
    | cons i L ih => exact Nat.add_le_add (low i) ih
  have u := bounds blocks
  have t := priceSum F
  rw [s,show [0,2,3].length = 3 by decide] at t
  have k := List.length_pos_of_mem m
  have eq : branchBlocks F = [2] := by
    obtain ⟨j,o⟩ := List.length_eq_one_iff.mp (show (branchBlocks F).length = 1 by omega)
    rw [o] at m
    rw [o,←List.mem_singleton.mp m]
  have force (L : List Nat) (k : (L.map (guaranteed F)).sum = (L.map d).sum) :
      ∀ i ∈ L, guaranteed F i = d i := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons,List.sum_cons] at k
      have := low i
      have := bounds L
      intro j y
      rcases List.mem_cons.mp y with rfl|o
      · omega
      exact ih (by omega) j o
  refine ⟨by omega,eq,high,Q,h,v,by omega,?_⟩
  intro i j;rw [force blocks (by omega) i j];exact w i j
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
