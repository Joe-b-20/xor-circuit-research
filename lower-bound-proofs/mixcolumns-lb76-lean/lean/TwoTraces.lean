import ThreeCuts
namespace MC.Cut.Strip.Fold.Triad.Core.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Bridge
open Bundle.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {P : Bundle.Plan}

def Candidates (F : List Gate) (P : Bundle.Plan) :=
  (affected F = [0,5,7] ∧
    blockCost P 2 + blockCost P 3 + Joint.paid F 1 + Joint.paid F 6 + Joint.paid F 7 ≤ 41 ∧
    Joint.paid F 6 + Joint.paid F 7 ≤ 4 ∧ 31 ≤ (F.filter (activePair 0 5)).length) ∨
  (affected F = [3,6,7] ∧ blockCost P 0 + blockCost P 2 + Joint.paid F 7 = 33 ∧ Joint.paid F 7 ≤ 1)

theorem candidates (p : Valid F) (l : F.length ≤ 76) (a : P.root = F) (v : Bundle.Valid P)
    (e : Compare F P) (t : Bundle.totalCost P ≤ 89) (n : (affected F).length = 3)
    (b : ¬[0,3] ⊆ affected F) : Bundle.totalCost P = 89 ∧ Candidates F P := by
  have x : 12 ≤ blockCost P 2 + gain P 1 := (linkCost v (i:=2) (by decide)).2.1
  have h : gain P 1 ≤ Joint.paid P.root 1 := (charge v (i:=1) (by decide)).1
  have m := (midCost v).1
  rcases five p l n b with s|s|s|s|s
  · exact (no027cheap p l a v e t (by rw [s];decide)).elim
  · have u : blockCost P 2 + blockCost P 3 + Joint.paid P.root 1 + Joint.paid P.root 6 + Joint.paid P.root 7 ≤ 41 := by
      apply Nat.le_of_not_gt;intro d
      have := cut057 p a v e (by rw [s];decide) (by omega) (by omega)
      omega
    have j : Bundle.totalCost P = 89 := by
      apply Classical.byContradiction;intro g
      have := Bundle.Stage.floor057 v (by omega);omega
    have small : Joint.paid P.root 6 + Joint.paid P.root 7 ≤ 4 := by omega
    rw [a] at small u
    refine ⟨j,.inl ⟨s,u,small,?_⟩⟩
    apply Nat.le_of_not_gt;intro cap
    have y := e 2 (by decide)
    have w := e 3 (by decide)
    simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at y w
    have sub : affected F ⊆ [0,5,7] := by rw [s];decide
    have z := price057 p sub (fun g f i r => SingleSupport.away05 p (by omega) g f r i)
    have k := Joint.paidSum v.fr
    rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
    simp [blockCost,unitCost] at x m
    rw [a] at k x h m
    omega
  · exact (no067cheap p l a v e t (by rw [s];decide)).elim
  · exact (no356cheap p l a v e t s).elim
  have w : 12 ≤ blockCost P 5 + gain P 4 := (linkCost v (i:=5) (by decide)).2.1
  have f : gain P 4 ≤ Joint.paid P.root 4 := (charge v (i:=4) (by decide)).1
  have u : blockCost P 0 + blockCost P 2 + Joint.paid P.root 7 ≤ 33 := by
    apply Nat.le_of_not_gt;intro d
    have := cut367 p a v e (by rw [s];decide) (by omega) (by omega)
    omega
  have i := (independent v).1
  have low : 33 ≤ blockCost P 0 + blockCost P 2 + Joint.paid P.root 7 := by
    by_cases z : Joint.paid P.root 7 = 0
    · obtain ⟨_,j,k,_⟩ := zero7 v t z
      omega
    omega
  have j : Bundle.totalCost P = 89 := by
    apply Classical.byContradiction;intro g
    have k := (gainBound v (i:=4) (by decide)).1
    have d := (linkCost v (i:=5) (by decide)).1
    obtain ⟨_,_,q,c,_,r,_⟩ := paidFacts v (by omega)
    have y : 13 ≤ blockCost P 5 + Joint.paid P.root 4 := by
      unfold Bundle.Stage.allowance at k;split at k <;> first | omega | split at k <;> omega
    have := cut367 p a v e (by rw [s];decide) (by omega) (by omega)
    omega
  rw [a] at u low
  exact ⟨j,.inr ⟨s,by omega,by omega⟩⟩

structure Trace (F : List Gate) : Prop where
  count : (affected F).length = 3
  fork : (branchBlocks F).length = 1
  rich : Rich F
  best : ∀ R : Bundle.Plan, R.root = F → Bundle.Valid R → 89 ≤ Bundle.totalCost R
  planExists : ∃ P : Bundle.Plan, P.root = F ∧ Bundle.Valid P ∧ Bundle.totalCost P = 89 ∧
    Candidates F P ∧ Compare F P ∧
    ∀ i ∈ blocks, amountIn i (Routes.size F) = guaranteed F i + amountIn i (Bundle.size P)
  exactPrice : ∀ i ∈ blocks, ExactSaving F i (guaranteed F i)
  light : ∀ i ∈ affected F, Drop.Light F i

theorem trace (p : Valid F) (l : F.length ≤ 76) (n : (affected F).length = 3)
    (b : ¬[0,3] ⊆ affected F) (r : routedCost F ≤ 96) : Trace F := by
  obtain ⟨y,q⟩ := oneBranch p l n b r
  obtain ⟨d,Q,e,h,v,a,o,w⟩ := regionMinimum p
  have cp : Compare F Q := by
    intro i m
    have := w i m
    have := priceAt (e i) rfl (validPlan p)
    omega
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
  obtain ⟨g,k⟩ := candidates p l h v cp (by omega) n b
  have z := force blocks (by omega)
  refine ⟨n,y,q,fun R i j => g ▸ o R i j,⟨Q,h,v,g,k,cp,fun i m => by rw [z i m];exact w i m⟩,?_,?_⟩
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

theorem route96 (ok : Computes F) (l : F.length ≤ 76) (r : routedCost F = 96) :
    Trace F ∨ ((affected F).length = 4 ∧ (branchBlocks F).length = 0 ∧ Saturated F) := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  rcases routeFork ok l r with ⟨n,_,_,b⟩ | z
  · refine .inl (trace p l n ?_ (by omega))
    intro s
    exact b.elim (fun v => v.2 (s (by decide))) (fun v => v.1 (s (by decide)))
  exact .inr z
#print axioms route96
end
end MC.Cut.Strip.Fold.Triad.Core.Three
