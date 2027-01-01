import DropSides
import BeyondThin
import DropReuse
import Complete93

namespace MC.Cut.Strip.Fold.Triad
open Routes Lens Flow Trail Portals Harbor Bridge Classical
noncomputable section

theorem history94 : Drop.History94 := by
  exact ⟨historical, fun p h => Fold.minimumTwo p h, fun p => Trail.pressure p,
    fun p h => Bridge.richOf p h, fun p i h => Fold.straightOf p i h,
    fun p h v => Fold.mustBranch p h v⟩

theorem unrestricted94 {G : List Gate} (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ 76 ≤ F.length ∧ F.length ≤ G.length ∧ Independent3 F ∧
      (∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a)) ∧
      94 ≤ routedCost F ∧ 94 + Routes.absent F ≤ F.length + Routes.repeats F ∧
      (routedCost F = 94 → Drop.Shape94 F) := by
  obtain ⟨F,p,n,q,y,c,d⟩ := Drop.nextBoundary history94 h l
  have := Routes.balance F
  exact ⟨F,p,MC.unrestricted76 p.ok,n,q,y,c,by omega,d⟩

theorem unrestrictedAt76 {G : List Gate} (h : Computes G) (l : G.length ≤ 76) :
    ∃ F, Valid F ∧ F.length = 76 ∧ Independent3 F ∧
      18 + Routes.absent F ≤ Routes.repeats F ∧
      (95 ≤ routedCost F ∨ (routedCost F = 94 ∧ (affected F).length = 2 ∧
          1 ≤ (branchBlocks F).length ∧ (branchBlocks F).length ≤ 2)) := by
  obtain ⟨F,p,k,n,q,_,_,c,_⟩ := unrestricted94 h (by omega)
  exact ⟨F,p,by omega,q,by omega,Drop.boundary76 history94 p (by omega)⟩

theorem unrestrictedSharing {F : List Gate} {M : List (Nat × Mask)}
    (p : Valid F) (r : Drop.Roster F M) :
    ∃ ρ, Lin ρ ∧ (∀ w ∈ M, ρ w.2 = 0) ∧ ∀ C, Drop.Admissible F ρ C →
      88 + (F.filter (Drop.credit F ρ)).length ≤ F.length + 5*M.length + Drop.residual F ρ C :=
  Drop.arbitrarySharing historical.cost p r

theorem unrestrictedSpan {F : List Gate} {M : List (Nat × Mask)}
    (p : Valid F) (r : Drop.Roster F M) :
    88 + (F.filter (Drop.removedBy F M)).length ≤ F.length + 5*M.length + Drop.extraTotal F M :=
  Drop.spanBound historical.cost p r

/-- At the boundary with two branches, both local saving bounds are sharp.
    Any uniform side must use stripe seven. -/
theorem branch94 {F : List Gate} (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 94)
    (two : (affected F).length = 2) (br : (branchBlocks F).length = 2) :
    ∀ r ∈ affected F, CanSave F r 3 ∧ (∀ n, CanSave F r n → n ≤ 3) ∧
      Drop.Light F r ∧ (∀ t X, Uniform F r t X → t = 7) := by
  have law := Beyond.both94Exact p c two br
  have ind := (historical.rank p (by omega)).resolve_right
    (fun h => by have := RankEdit.Pair.pairCase78 p h; omega)
  intro r m
  obtain ⟨a,b,d⟩ := law r m
  refine ⟨a,b,d,?_⟩
  intro t X u
  have pick : ∃ s ∈ affected F, ∀ j ∈ affected F, j = r ∨ j = s := by
    match h : affected F with
    | [] | [_] | _::_::_::_ => simp [h] at two
    | [i,j] =>
      simp [h] at m
      rcases m with rfl|rfl
      · exact ⟨j,by simp,by simp⟩
      exact ⟨i,by simp,by simp [or_comm]⟩
  obtain ⟨s,n,k⟩ := pick
  exact Drop.lightSide historical.cost p ind l u (Bridge.entryAt p m)
    (fun _ _ v => k _ (historical.affectedOf p v)) (law s n).2.2

/-- Regional savings are over all valid plans with root F. -/
def ExactSaving (F : List Gate) (s n : Nat) :=
  CanSave F s n ∧ ∀ m, CanSave F s m → m ≤ n

theorem lone94 {F : List Gate} (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 94)
    (two : (affected F).length = 2) (one : (branchBlocks F).length = 1) :
    ∃ r s, r ∈ affected F ∧ s ∈ branchBlocks F ∧ r ≠ s ∧
    ((Rich F ∧ ExactSaving F r 2 ∧ ExactSaving F s 4 ∧ ¬Drop.Light F s) ∨
     (F.length = 77 ∧ ¬Rich F ∧ ExactSaving F r 2 ∧ ExactSaving F s 3 ∧
       Drop.Light F s ∧ ∃ X, Fold.Band F r 7 X)) := by
  have ex : ∃ s, branchBlocks F = [s] := by
    match h : branchBlocks F with
    | [] | _::_::_ => simp [h] at one
    | [s] => exact ⟨s,rfl⟩
  obtain ⟨s,es⟩ := ex
  have ms : s ∈ branchBlocks F := by simp [es]
  have y := (List.mem_filter.mp ms).1
  have pick : ∃ r ∈ affected F, r ≠ s ∧ ∀ j ∈ affected F, j = r ∨ j = s := by
    have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
    match h : affected F with
    | [] | [_] | _::_::_::_ => simp [h] at two
    | [i,j] =>
      simp [h] at nd y
      rcases y with rfl|rfl
      · exact ⟨j,by simp,Ne.symm nd,by simp [or_comm]⟩
      exact ⟨i,by simp,nd,by simp⟩
  obtain ⟨r,x,ne,k⟩ := pick
  have plain : ¬(¬Single F (atBlock r) ∨ Forked F r) := by
    intro u
    have m : r ∈ branchBlocks F := List.mem_filter.mpr ⟨x,decide_eq_true u⟩
    exact ne (by simpa [es] using m)
  have a : CanSave F r 2 := by
    have t := floorIn p r
    rwa [guaranteed,if_pos (of_decide_eq_true (List.mem_filter.mp x).2),if_neg plain] at t
  have b := Beyond.branchCredit p ms
  have u := (List.mem_filter.mp x).1
  have w := (List.mem_filter.mp y).1
  obtain ⟨_,d,X,mx,nx,imp⟩ := Fold.straightOf p r plain
  obtain ⟨t,st,loc⟩ := laneStage p mx nx
  have band : Fold.Band F r t X := ⟨st,loc,mx,nx,d,imp⟩
  have cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s :=
    fun _ _ h => k _ (historical.affectedOf p h)
  have block := fun z => Drop.noLightAt historical p l z band (fun v => plain (.inr v)) cov
  refine ⟨r,s,x,ms,ne,?_⟩
  by_cases rich : Rich F
  · have no := block (.inl rich)
    have hit : ∃ n, CanSave F s n ∧ 4 ≤ n := by
      apply Classical.byContradiction;intro bad
      exact no (Beyond.shape p y (by
        intro m v
        exact Nat.le_of_not_gt (fun h => bad ⟨m,v,by omega⟩)))
    obtain ⟨n,save,hi⟩ := hit
    have eq : n = 4 := by have := Beyond.pairBudget p u w ne a save;omega
    subst n
    refine .inl ⟨rich,⟨a,?_⟩,⟨save,?_⟩,no⟩
    · intro m v;have := Beyond.pairBudget p u w ne v save;omega
    intro m v;have := Beyond.pairBudget p u w ne a v;omega
  have cap (n) (v : CanSave F s n) : n ≤ 3 := by
    have := Beyond.sparsePair p rich u w ne a v;omega
  have sh := Beyond.shape p y cap
  have len : 76 < F.length := Nat.lt_of_not_ge (fun low => block (.inr low) sh)
  have ind := RankEdit.Pair.rank77 p l
  have uniform : Uniform F r t X := ⟨st,loc,mx,nx,imp⟩
  have h := Drop.lightSide historical.cost p ind l uniform (Bridge.entryAt p x) cov sh
  subst t
  refine .inr ⟨by omega,rich,⟨a,?_⟩,⟨b,cap⟩,sh,X,band⟩
  intro m v;have := Beyond.sparsePair p rich u w ne v b;omega

/-- Every fresh 76-gate representative on the boundary admits an optimal
    bundle with its own root. The two exact savings sum to six. -/
theorem tight76 {F : List Gate} (p : Valid F) (l : F.length ≤ 76) (c : routedCost F = 94) :
    Rich F ∧ (∃ Q : Bundle.Plan, Q.root = F ∧ Bundle.Valid Q ∧ Bundle.totalCost Q = 88) ∧
      ∃ r ∈ affected F, ∃ s ∈ affected F, r ≠ s ∧
        ((ExactSaving F r 2 ∧ ExactSaving F s 4 ∧ ¬Drop.Light F s) ∨
         (ExactSaving F r 3 ∧ ExactSaving F s 3 ∧ Drop.Light F r ∧ Drop.Light F s)) := by
  obtain ⟨_,two,lo,hi⟩ := (Drop.boundary76 history94 p l).resolve_left (by omega)
  have pair {r s i j : Nat} (a : r ∈ affected F) (b : s ∈ affected F) (ne : r ≠ s)
      (u : ExactSaving F r i) (v : ExactSaving F s j) (sum : i+j=6) :
      ∃ Q : Bundle.Plan, Q.root = F ∧ Bundle.Valid Q ∧ Bundle.totalCost Q = 88 := by
    obtain ⟨Q,eq,w,h⟩ := Beyond.pairPlan p (List.mem_filter.mp a).1 (List.mem_filter.mp b).1 ne u.1 v.1
    have := Bundle.cost88 w
    exact ⟨Q,eq,w,by omega⟩
  by_cases one : (branchBlocks F).length = 1
  · obtain ⟨r,s,a,m,ne,h⟩ := lone94 p (by omega) c two one
    obtain ⟨rich,u,v,d⟩ := h.resolve_right (fun bad => by have := bad.1;omega)
    have b := (List.mem_filter.mp m).1
    exact ⟨rich,pair a b ne u v rfl,r,a,s,b,ne,.inl ⟨u,v,d⟩⟩
  have br : (branchBlocks F).length = 2 := by omega
  have rich := Bridge.richOf p (by omega)
  have pick : ∃ r ∈ affected F, ∃ s ∈ affected F, r ≠ s := by
    have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
    match h : affected F with
    | [] | [_] | _::_::_::_ => simp [h] at two
    | [r,s] => exact ⟨r,by simp,s,by simp,by simpa [h] using nd⟩
  obtain ⟨r,a,s,b,ne⟩ := pick
  have w := branch94 p (by omega) c two br
  obtain ⟨u,h,f,_⟩ := w r a
  obtain ⟨v,k,g,_⟩ := w s b
  have i : ExactSaving F r 3 := ⟨u,h⟩
  have j : ExactSaving F s 3 := ⟨v,k⟩
  exact ⟨rich,pair a b ne i j rfl,r,a,s,b,ne,.inr ⟨i,j,f,g⟩⟩

theorem unrestrictedReuse {F : List Gate} {M : List (Nat × Mask)}
    (p : Valid F) (r : Drop.Roster F M) :
    88 ≤ Joint.kept F + Drop.reuseCost F M F + 5*M.length :=
  Drop.reuseBound historical.cost p r

/-- A single representative must satisfy all mask selections simultaneously. -/
theorem sameStage76 {G : List Gate} (h : Computes G) (l : G.length ≤ 76) :
    ∃ F, Valid F ∧ F.length = 76 ∧ Independent3 F ∧
      18 + Routes.absent F ≤ Routes.repeats F ∧
      (∀ M, Drop.Roster F M →
        88 ≤ Joint.kept F + Drop.reuseCost F M F + 5*M.length ∧
        12 + (F.filter (Drop.removedBy F M)).length ≤ 5*M.length + Drop.extraTotal F M) ∧
      (95 ≤ routedCost F ∨
        (routedCost F = 94 ∧ (affected F).length = 2 ∧ Rich F ∧
          (∃ Q : Bundle.Plan, Q.root = F ∧ Bundle.Valid Q ∧ Bundle.totalCost Q = 88) ∧
          ∃ r ∈ affected F, ∃ s ∈ affected F, r ≠ s ∧
            ((ExactSaving F r 2 ∧ ExactSaving F s 4 ∧ ¬Drop.Light F s) ∨
             (ExactSaving F r 3 ∧ ExactSaving F s 3 ∧ Drop.Light F r ∧ Drop.Light F s)))) := by
  obtain ⟨F,p,n,i,reps,choices⟩ := unrestrictedAt76 h l
  refine ⟨F,p,n,i,reps,?_,?_⟩
  · intro M d;refine ⟨unrestrictedReuse p d,?_⟩;have := unrestrictedSpan p d;omega
  rcases choices with high|⟨c,two,_⟩
  · exact .inl high
  exact .inr ⟨c,two,tight76 p (by omega) c⟩

/-- A counterexample to optimality has one representative satisfying the
    old constraints, every reuse test, and the new small-cost restrictions. -/
structure Candidate (F : List Gate) : Prop where
  previous : SpanX.Obstruction F
  low : 76 ≤ F.length
  high : F.length ≤ 87
  every : ∀ M, Drop.Roster F M →
    88 ≤ Joint.kept F + Drop.reuseCost F M F + 5*M.length
  short : F.length ≤ 77 → Independent3 F ∧ 94 ≤ routedCost F ∧
    94 + Routes.absent F ≤ F.length + Routes.repeats F ∧
    (∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a)) ∧
    (routedCost F = 94 → Drop.Shape94 F)
  exact : F.length ≤ 76 → routedCost F = 94 →
    Rich F ∧ (∃ Q : Bundle.Plan, Q.root = F ∧ Bundle.Valid Q ∧ Bundle.totalCost Q = 88) ∧
      ∃ r ∈ affected F, ∃ s ∈ affected F, r ≠ s ∧
        ((ExactSaving F r 2 ∧ ExactSaving F s 4 ∧ ¬Drop.Light F s) ∨
         (ExactSaving F r 3 ∧ ExactSaving F s 3 ∧ Drop.Light F r ∧ Drop.Light F s))

theorem reduce87 {G : List Gate} (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Candidate F := by
  obtain ⟨F,n,b⟩ := SpanX.reduction88 h l
  have p := b.valid
  refine ⟨F,n,b,MC.unrestricted76 p.ok,by omega,fun _ => unrestrictedReuse p,?_,tight76 p⟩
  intro k
  have high := charge94 historical p k
  have := Routes.balance F
  exact ⟨RankEdit.Pair.rank77 p k,high,by omega,RankEdit.outside77 p k,Drop.classify94 history94 p k⟩

/-- The remaining mathematical question is whether a Candidate exists. -/
theorem optimalIffNoCandidate : MC.Optimal88 ↔ ¬∃ F, Candidate F := by
  constructor
  · rintro ⟨_,h⟩ ⟨F,c⟩
    have := h F c.previous.valid.ok
    have := c.high
    omega
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt; intro k
  obtain ⟨F,_,b⟩ := reduce87 h (by omega)
  exact none ⟨F,b⟩

#print axioms optimalIffNoCandidate
#print axioms reduce87
#print axioms unrestrictedReuse
#print axioms sameStage76
#print axioms tight76
#print axioms lone94
#print axioms branch94
#print axioms unrestrictedSpan
#print axioms unrestricted94
#print axioms unrestrictedAt76
#print axioms unrestrictedSharing
end
end MC.Cut.Strip.Fold.Triad
