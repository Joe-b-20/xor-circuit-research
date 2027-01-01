import StageExclusion

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Physical
open Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

def Tight89 (F : List Gate) :=
    (∃ P : Bundle.Plan, P.root = F ∧ Bundle.Valid P ∧ Bundle.totalCost P = 89 ∧
      ∀ r ∈ blocks, amountIn r (Routes.size F) =
        guaranteed F r + amountIn r (Bundle.size P)) ∧
    (∀ r ∈ blocks, ExactSaving F r (guaranteed F r)) ∧
    (∀ r ∈ affected F, Drop.Light F r)

theorem tight89 (ok : Computes F) (l : F.length ≤ 76)
    (c : routedCost F = 89 + 2*(affected F).length + (branchBlocks F).length) : Tight89 F := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  obtain ⟨d,Q,e,h,v,a,_,w⟩ := regionMinimum p
  have b := QuietRoutes.plans89 ok l Q h v
  have low (r) : guaranteed F r ≤ d r := (e r).2 _ (floorIn p r)
  have bounds (L : List Nat) : (L.map (guaranteed F)).sum ≤ (L.map d).sum := by
    induction L with
    | nil => simp
    | cons i L ih => exact Nat.add_le_add (low i) ih
  have u := bounds blocks
  have s := priceSum F
  have force (L : List Nat) (k : (L.map (guaranteed F)).sum = (L.map d).sum) :
      ∀ i ∈ L, guaranteed F i = d i := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have := bounds L
      have := low i
      simp only [List.map_cons,List.sum_cons] at k
      intro j m
      rcases List.mem_cons.mp m with rfl|q
      · omega
      exact ih (by omega) j q
  have z := force blocks (by omega)
  refine ⟨⟨Q,h,v,by omega,fun r m => by rw [z r m];exact w r m⟩,?_,?_⟩
  · intro r m;rw [z r m];exact e r
  intro r m
  apply Beyond.shape p m
  intro n g
  have := (e r).2 n g
  have z := z r (List.mem_filter.mp m).1
  unfold guaranteed at z
  split at z
  · split at z <;> omega
  omega

end
section
variable {F : List Gate}
private def taken (a b c d e f : Bool) : List Nat :=
  (if a then [0] else []) ++ (if b then [2] else []) ++ (if c then [3] else []) ++
  (if d then [5] else []) ++ (if e then [6] else []) ++ (if f then [7] else [])


def patterns98 : List (List Nat) :=
  [[0,2,3,5],[0,2,3,6],[0,2,5,7],[0,2,6,7],[2,3,5,7],[2,3,6,7]]

def patterns76 : List (List Nat) := patterns98 ++
  [[0,3,5,6],[0,5,6,7],[3,5,6,7],
   [0,2,3,5,6],[0,2,3,5,7],[0,2,3,6,7],[0,2,5,6,7],[0,3,5,6,7],[2,3,5,6,7],
   [0,2,3,5,6,7]]

theorem patternSizes : patterns76.Nodup ∧ patterns76.length = 16 ∧
    patterns98.Nodup ∧ patterns98.length = 6 := by decide

private def allowed (A : List Nat) : Prop :=
  twoOf A 0 3 7 → twoOf A 2 5 6 → A ∈ patterns76 ∧
    (A.length = 4 → 2 ∈ A → A ∈ patterns98)

private instance decTwo (A : List Nat) (i j k : Nat) : Decidable (twoOf A i j k) := by
  unfold twoOf
  infer_instance
private instance (A : List Nat) : Decidable (allowed A) := by
  letI : Decidable (A ∈ patterns76) := inferInstance
  letI : Decidable (A ∈ patterns98) := inferInstance
  unfold allowed
  infer_instance

open Classical
private theorem classifyEdge (F : List Gate) : allowed (affected F) := by
  have tab : ∀ a b c d e f : Bool, allowed (taken a b c d e f) := by native_decide
  let P := fun r => decide (crosses F r)
  change allowed (blocks.filter P)
  have rule (L R : List Nat) (i : Nat) :
      (i::L).filter P ++ R = (if P i then [i] else []) ++ (L.filter P ++ R) := by
    rw [List.filter_cons];split <;> simp
  have step (i : Nat) (L : List Nat) :
      (i::L).filter P = (if P i then [i] else []) ++ L.filter P := by
    simpa using rule L [] i
  unfold blocks
  simp only [step,List.filter_nil,List.append_nil]
  simpa only [taken,List.append_assoc] using tab (P 0) (P 2) (P 3) (P 5) (P 6) (P 7)


/-- All candidates of size 76 must satisfy these restrictions. The finite
    lists are necessary patterns only. They do not assert attainability. -/
theorem patterns (ok : Computes F) (l : F.length ≤ 76) :
    affected F ∈ patterns76 ∧ (routedCost F = 98 → affected F ∈ patterns98) := by
  obtain ⟨a,b⟩ := triangles76 ok l
  obtain ⟨c,d⟩ := classifyEdge F a b
  refine ⟨c,fun h => ?_⟩
  obtain ⟨n,j,_⟩ := exactFour ok l (Nat.le_of_eq h)
  exact d n (List.mem_filter.mp j).1

theorem edge98 (ok : Computes F) (l : F.length ≤ 76) (h : routedCost F = 98) :
    affected F ∈ patterns98 ∧ branchBlocks F = [2] ∧
    Tight89 F ∧ (∀ r ∈ affected F, Drop.Light F r) := by
  obtain ⟨n,j,_⟩ := at98 ok l h
  have w := tight89 ok l (by rw [h,n,j];decide)
  exact ⟨(patterns ok l).2 h,j,w,w.2.2⟩

theorem nonLight99 (ok : Computes F) (l : F.length ≤ 76)
    (h : ∃ r ∈ affected F, ¬Drop.Light F r) : 99 ≤ routedCost F := by
  have := (routed98 ok l).2.1
  apply Nat.le_of_not_gt;intro c
  obtain ⟨r,m,n⟩ := h
  exact n ((edge98 ok l (by omega)).2.2.2 r m)

/-- The physical lower endpoint in the submitted, unrestricted model. -/
structure Endpoint76 (F : List Gate) : Prop where
  computes : Computes F
  physical : F.length = 76
  blocksLeft : affected F ∈ patterns76
  stage : ¬(MC.Cut.stage MC.witness).Perm (MC.Cut.stage F)
  plans : ∀ Q : Bundle.Plan, Q.root = F → Bundle.Valid Q → 89 ≤ Bundle.totalCost Q
  projected : 89 ≤ Lens.cost F ∧ 13 + Lens.blanks F ≤ Lens.copies F
  strict : 89 + 2 * (affected F).length + (branchBlocks F).length ≤ routedCost F
  routed : 98 ≤ routedCost F ∧ 22 + Routes.absent F ≤ Routes.repeats F
  edge : routedCost F = 98 → affected F ∈ patterns98 ∧ branchBlocks F = [2] ∧ Tight89 F
  sharing : ¬safe F [] ∨ 6 + over F ≤ debt F []
  replay : Hybrid.saved (Hybrid.canonical F) F ≤ 42

theorem endpoint76 (ok : Computes F) (l : F.length ≤ 76) : Endpoint76 F := by
  obtain ⟨e,a,b⟩ := routed98 ok l
  have k := (Hybrid.universal ok).2
  refine ⟨ok,e,(patterns ok l).1,differentStage ok l,QuietRoutes.plans89 ok l,
    projected89 ok l,strictPressure ok l,⟨a,b⟩,?_,necessaryExits ok l,by omega⟩
  intro h
  obtain ⟨x,y,z,_⟩ := edge98 ok l h
  exact ⟨x,y,z⟩

theorem nextPhysical : (∀ F, Computes F → 77 ≤ F.length) ↔ ¬ ∃ F, Endpoint76 F := by
  constructor
  · rintro h ⟨F,t⟩
    have := h F t.computes
    have := t.physical
    omega
  intro n F ok
  apply Nat.le_of_not_gt;intro l
  exact n ⟨F,endpoint76 ok (by omega)⟩

#print axioms endpoint76
#print axioms nextPhysical
end
end MC.Cut.Strip.Fold.Triad.Core
