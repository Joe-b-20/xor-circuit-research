import DistinctPool
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
def regional (B : Nat → Bool) (d : Rate) := ((blocks.filter B).map d).sum
def load (F : List Gate) (B : Nat → Bool) :=
  regional B (fun r => amountIn r (Routes.size F))
def overlapTax (F : List Gate) (B : Nat → Bool) := load F B - alone F B
def forced (F : List Gate) (B : Nat → Bool) :=
  load F B + kept F - (outside F (fun r => !B r)).length

theorem poolBound {D : Nat → List Gate} (p : Minimum F) (w : Offers F B D) :
    alone F B ≤ bill B D := by
  have a := reusable p w
  have b := (newSpec (free F B) ((basket B D).map val)).2.2
  rw [List.length_map,basketLength] at b
  exact Nat.le_trans a b

theorem separateOffer (p : Bundle.Valid P) (h : P.root = F) (B : Nat → Bool) :
    ∃ D, Offers F B D ∧ bill B D = regional B (fun r => amountIn r (Bundle.size P)) := by
  have a : ∀ r, ∃ L, r ∈ blocks → Offer F r L ∧ L.length = amountIn r (Bundle.size P) := by
    intro r
    by_cases m : r ∈ blocks
    · obtain ⟨L,y,u,d⟩ := packBlock p m
      subst F
      exact ⟨L,fun _ => ⟨⟨y,u⟩,d⟩⟩
    exact ⟨[],fun d => (m d).elim⟩
  let D := fun r => Classical.choose (a r)
  have t (r) (m : r ∈ blocks) : Offer F r (D r) ∧ (D r).length = amountIn r (Bundle.size P) :=
    Classical.choose_spec (a r) m
  refine ⟨D,fun r m _ => (t r m).1,?_⟩
  unfold bill regional;congr 1;apply List.map_congr_left
  exact fun i m => (t i (List.mem_filter.mp m).1).2

theorem cutBound (p : Minimum F) (v : Bundle.Valid P) (h : P.root = F) (B : Nat → Bool) :
    alone F B ≤ regional B (fun r => amountIn r (Bundle.size P)) := by
  obtain ⟨D,t,e⟩ := separateOffer v h B
  rw [←e];exact poolBound p t

theorem cutStrict (p : Least F) (v : Bundle.Valid P) (h : P.root = F) (B : Nat → Bool)
    (a : coupled F B) : alone F B < regional B (fun r => amountIn r (Bundle.size P)) := by
  obtain ⟨D,t,e⟩ := separateOffer v h B
  rw [←e];exact strictCost p t a

theorem regionalSplit (B : Nat → Bool) (d : Rate) :
    regional B d + regional (fun i => !B i) d = (blocks.map d).sum := by
  unfold regional;generalize blocks = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.filter_cons,List.filter_cons,List.map_cons,List.sum_cons]
    cases B i <;> simp <;> omega

theorem regionalBudget {d : Rate}
    (q : ∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size P))
    (B : Nat → Bool) :
    load F B = regional B d + regional B (fun r => amountIn r (Bundle.size P)) := by
  unfold load regional
  generalize e : blocks.filter B = L
  have u : L ⊆ blocks := by rw [←e];exact List.filter_sublist.subset
  clear e
  induction L with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨m,t⟩ := List.cons_subset.mp u
    simp only [List.map_cons,List.sum_cons,q _ m,ih t];omega

/-- An assignment-free internal count. Each gate with k uses inside B
    forces k-1 repetitions there even when the free use is chosen in B. -/
theorem forcedCount (_p : Valid F) (B : Nat → Bool) :
    load F B + kept F = (outside F (fun r => !B r)).length + (F.map fun g => ((usesAt F g).filter fun i => B (block i)).length - 1).sum := by
  have splitSum (L : List Nat) (D : Nat → Bool) (f : Rate) :
      ((L.filter D).map f).sum = (L.map fun i => if D i then f i else 0).sum := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons]
      cases D i <;> simp [ih]
  have identity (f : Rate) : regional B (fun r => amountIn r f) =
      ((positions.filter fun i => B (block i)).map f).sum := by
    rw [regional,splitSum,splitSum,←Trail.account]
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases a : B i
    · rw [if_pos a];unfold amountIn;congr 1
      apply List.map_congr_left;intro j _
      by_cases u : block j = i <;> simp [u,a]
    rw [if_neg a];symm;apply zeros
    intro x m;obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    by_cases u : block j = i <;> simp [u,a]
  have valCount (G : List Gate) :
      ((positions.filter fun i => B (block i)).map (fun j => (G.filter (privateAt F j)).length)).sum +
        (G.filter (fun g => (stage F).contains (val g))).length =
      (G.filter (wanted F (fun r => !(!B r)))).length +
        (G.map fun g => ((usesAt F g).filter fun i => B (block i)).length - 1).sum := by
    induction G with
    | nil => simp;apply zeros;intro _ m;obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;rfl
    | cons g G ih =>
      have step (C : List Nat) :
          (C.map fun j => ((g::G).filter (privateAt F j)).length).sum =
          (C.filter fun j => privateAt F j g).length +
            (C.map fun j => (G.filter (privateAt F j)).length).sum := by
        induction C with
        | nil => simp
        | cons j C i =>
          rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,i,List.filter_cons,List.filter_cons]
          cases privateAt F j g <;> simp <;> omega
      have z : (positions.filter (fun i => B (block i))).filter (fun j => privateAt F j g) =
          (usesAt F g).filter fun j => B (block j) := by
        rw [usesAt,List.filter_filter,List.filter_filter]
        apply List.filter_congr;intro i _;exact Bool.and_comm _ _
      let V := (usesAt F g).filter (fun i => B (block i))
      have e : wanted F (fun r => !(!B r)) g ↔ val g ∈ stage F ∨ 0 < V.length := by
        simp only [wanted,Bool.not_not,decide_eq_true_eq]
        constructor
        · rintro (a|⟨i,s,o,y⟩)
          · exact .inl a
          by_cases n : val g ∈ stage F
          · exact .inl n
          exact .inr (List.length_pos_of_mem (List.mem_filter.mpr
            ⟨Lens.charged s (decide_eq_true (.inl y)) n,by rw [blockPlace];exact o⟩))
        rintro (a|l)
        · exact .inl a
        obtain ⟨i,w⟩ := List.exists_mem_of_length_pos l
        obtain ⟨a,b⟩ := List.mem_filter.mp w
        obtain ⟨j,s,y,rfl⟩ := placeOf a
        rw [blockPlace] at b
        exact .inr ⟨j,s,b,y⟩
      have y : val g ∈ stage F → V.length = 0 := by
        intro a;apply Nat.eq_zero_of_not_pos;intro b
        obtain ⟨i,w⟩ := List.exists_mem_of_length_pos b
        exact nonstage (List.mem_filter.mp w).1 a
      rw [step,z,List.filter_cons,List.filter_cons,List.map_cons,List.sum_cons]
      simp only [List.contains_iff_mem,e]
      dsimp [V] at y ⊢
      have ar (a b c d n : Nat) (t : Prop) [Decidable t]
          (u : a + b = c + d) (v : t → n = 0) :
          n + a + (if t then b+1 else b) =
            (if t ∨ 0 < n then c+1 else c) + (n - 1 + d) := by
        by_cases w : t
        · simp [w,v w];omega
        by_cases q : 0 < n <;> simp [w,q] <;> omega
      rw [apply_ite List.length,apply_ite List.length,List.length_cons,List.length_cons]
      exact ar _ _ _ _ _ _ ih y
  have u := valCount F
  rw [load,identity];exact u

theorem forcedFormula (p : Valid F) (B : Nat → Bool) :
    forced F B = (F.map fun g => ((usesAt F g).filter fun i => B (block i)).length - 1).sum := by
  rw [forced,forcedCount p B,Nat.add_sub_cancel_left]
end
end MC.Cut.Strip.Fold.Triad.Core
