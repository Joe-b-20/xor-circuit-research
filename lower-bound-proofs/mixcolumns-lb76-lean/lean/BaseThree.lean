import ForestCertificate
namespace MC.Cut.Strip.Fold.Triad.Core.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Bridge
open Bundle.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {P : Bundle.Plan}
private def selectedBlocks (a b c d e f : Bool) : List Nat :=
  (if a then [0] else []) ++ (if b then [2] else []) ++ (if c then [3] else []) ++
  (if d then [5] else []) ++ (if e then [6] else []) ++ (if f then [7] else [])

private def trios (A : List Nat) : Prop :=
  A.length = 3 → (0 ∈ A ∨ 3 ∈ A) → ¬ [0,3] ⊆ A →
  (¬A ⊆ [2,3,6] ∧ ¬A ⊆ [0,2,5] ∧ ¬A ⊆ [0,2,6]) →
  ¬A ⊆ [2,3,7] → ¬A ⊆ [3,5,7] → ¬A ⊆ [2,3,5] → ¬A ⊆ [0,5,6] →
  A = [0,2,7] ∨ A = [0,5,7] ∨ A = [0,6,7] ∨ A = [3,5,6] ∨ A = [3,6,7]
private instance (A : List Nat) : Decidable (trios A) := by unfold trios;infer_instance

private theorem classify (F : List Gate) : trios (affected F) := by
  have tab : ∀ a b c d e f : Bool, trios (selectedBlocks a b c d e f) := by native_decide
  let P := fun r => decide (crosses F r)
  change trios (blocks.filter P)
  have rule (L R : List Nat) (i : Nat) :
      (i::L).filter P ++ R = (if P i then [i] else []) ++ (L.filter P ++ R) := by
    rw [List.filter_cons];split <;> simp
  have step (i : Nat) (L : List Nat) :
      (i::L).filter P = (if P i then [i] else []) ++ L.filter P := by
    simpa using rule L [] i
  unfold blocks
  simp only [step,List.filter_nil,List.append_nil]
  simpa only [selectedBlocks,List.append_assoc] using tab (P 0) (P 2) (P 3) (P 5) (P 6) (P 7)

theorem five (p : Valid F) (l : F.length ≤ 76) (n : (affected F).length = 3)
    (b : ¬[0,3] ⊆ affected F) :
    affected F = [0,2,7] ∨ affected F = [0,5,7] ∨ affected F = [0,6,7] ∨
    affected F = [3,5,6] ∨ affected F = [3,6,7] :=
  classify F n (mustCross p (by omega)) b (excluded p (by omega))
    (fun w => by have := last237 p w;omega) (fun w => by have := last357 p w;omega)
    (fun w => by have := last235Strong p w;omega) (fun w => by have := last056 p w;omega)

def Compare (F : List Gate) (P : Bundle.Plan) : Prop :=
    ∀ r ∈ blocks, amountIn r (Bundle.size P) ≤ amountIn r (Bundle.size (plan F))

theorem compared (p : Valid F) :
    ∃ P : Bundle.Plan, P.root = F ∧ Bundle.Valid P ∧ Compare F P ∧
      Bundle.totalCost P + 2*(affected F).length + (branchBlocks F).length ≤ routedCost F ∧
      (∀ R : Bundle.Plan, R.root = F → Bundle.Valid R → Bundle.totalCost P ≤ Bundle.totalCost R) := by
  obtain ⟨d,P,u,e,v,w,k,y⟩ := regionMinimum p
  have low (r) : guaranteed F r ≤ d r := (u r).2 _ (floorIn p r)
  have bounds (L : List Nat) : (L.map (guaranteed F)).sum ≤ (L.map d).sum := by
    induction L with
    | nil => simp
    | cons i L ih => exact Nat.add_le_add (low i) ih
  have := bounds blocks
  have := priceSum F
  refine ⟨P,e,v,?_,by omega,k⟩
  intro i m
  have := y i m
  have := priceAt (u i) rfl (validPlan p)
  omega

theorem cut057 (p : Valid F) (a : P.root = F) (v : Bundle.Valid P) (e : Compare F P)
    (sub : affected F ⊆ [0,5,7]) (b : 42 ≤ blockCost P 2 + blockCost P 3 + Joint.paid P.root 1 + Joint.paid P.root 6 + Joint.paid P.root 7)
    (d : 37 ≤ blockCost P 2 + blockCost P 3 + Joint.paid P.root 1 + Joint.paid P.root 7) : 77 ≤ F.length := by
  have k := Joint.paidSum v.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  simp [blockCost,unitCost] at b d
  rw [a] at k b d

  have u2 := e (2) (by decide)
  have u3 := e (3) (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u2 u3
  have s : [2, 3, 4] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 0 5 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (5:Nat) ≠ 0),Nat.add_zero] at q
  apply Nat.le_of_not_gt;intro small
  have cap : (F.filter (activePair 0 5)).length ≤ 30 := by omega
  have z := price057 p sub (fun g m l r => SingleSupport.away05 p cap g m r l)
  omega

theorem cut067 (p : Valid F) (a : P.root = F) (v : Bundle.Valid P) (e : Compare F P)
    (sub : affected F ⊆ [0,6,7]) (b : 50 ≤ blockCost P 2 + blockCost P 3 + blockCost P 5 + Joint.paid P.root 1 + Joint.paid P.root 7) : 77 ≤ F.length := by
  have k := Joint.paidSum v.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  simp [blockCost,unitCost] at b
  rw [a] at k b

  have u := e (2) (by decide)
  have y := e (3) (by decide)
  have z := e (5) (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u y z
  have s : [2,3,4,5] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 0 6 (by native_decide) (by native_decide)
  have d := MaskBound.bound06 p
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 0),Nat.add_zero] at q
  omega

theorem cut356 (p : Valid F) (a : P.root = F) (v : Bundle.Valid P) (e : Compare F P)
    (sub : affected F ⊆ [3,5,6]) (b : 45 ≤ blockCost P 0 + blockCost P 2 + blockCost P 7 + Joint.paid P.root 5 + Joint.paid P.root 6) : 77 ≤ F.length := by
  have k := Joint.paidSum v.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  simp [blockCost,unitCost] at b
  rw [a] at k b

  have u := e (0) (by decide)
  have y := e (2) (by decide)
  have z := e (7) (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u y z
  have s : [0,1,2,7] ⊆ positions := by decide
  have q := Physical.physicalFamily p s (by decide) (Physical.cleanOf F s sub (by decide)) (D:=[6])
    (by decide) (by native_decide) (by decide) 3 4 (by native_decide) (by native_decide)
  have d := Multi.adjacent p (i:=3) (by decide)
  rw [Multi.pair_eq,show Multi.requirement 3 = 28 by decide,show (3+1)%8=4 by decide] at d
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (4:Nat) ≠ 3),Nat.add_zero] at q
  omega

theorem cut367 (p : Valid F) (a : P.root = F) (v : Bundle.Valid P) (e : Compare F P)
    (sub : affected F ⊆ [3,6,7]) (b : 46 ≤ blockCost P 0 + blockCost P 2 + blockCost P 5 + Joint.paid P.root 4 + Joint.paid P.root 7)
    (d : 34 ≤ blockCost P 0 + blockCost P 2 + Joint.paid P.root 7 + Joint.paid P.root 5) : 77 ≤ F.length := by
  have k := Joint.paidSum v.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  simp [blockCost,unitCost] at b d
  rw [a] at k b d

  have u0 := e (0) (by decide)
  have u2 := e (2) (by decide)
  have u5 := e (5) (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u0 u2 u5
  have s : [0, 1, 2, 5] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 3 6 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 3),Nat.add_zero] at q
  apply Nat.le_of_not_gt;intro small
  have cap : (F.filter (activePair 3 6)).length ≤ 30 := by omega
  have z := price367 p sub (SingleSupport.away36 p cap)
  omega
end
end MC.Cut.Strip.Fold.Triad.Core.Three
