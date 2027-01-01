import TriConnect
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {i j t s k : Nat} {x y z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask}

def Mixed (F : List Gate) (ρ : Mask → Mask) (s k : Nat) (g : Gate) :=
  val g ∉ stage F ∧ ∃ i ∈ positions, block i = s ∧ usedAt F i (val g) ∧
    ¬localTo k (seeAt i (ρ (val g))) ∧ ∃ x, (x = g.1 ∨ x = g.2) ∧ x ∉ stage F ∧
    localTo k (seeAt i (ρ x)) ∧ seeAt i (ρ x) ≠ 0

def mix (F : List Gate) (ρ : Mask → Mask) (s k : Nat) :=
  F.filter fun g => decide (Mixed F ρ s k g)

/-- Different blocks overlap on at most one stripe. If one full wire contributes
a nonzero value on k, every full wire viewed through the same overlap is on k. -/
theorem mixedOverlap (a : i ∈ positions) (b : j ∈ positions) (ne : block i ≠ block j)
    (ks : k ∈ positions) (hx : seeAt j x = x) (hy : seeAt j y = y)
    (kx : localTo k (seeAt i x)) (vx : seeAt i x ≠ 0) : localTo k (seeAt i y) := by
  have law : ∀ i ∈ positions, ∀ j ∈ positions, block i ≠ block j →
      (positions.any fun r => Lens.window i &&& Lens.window j &&& stripe r ==
        Lens.window i &&& Lens.window j) := by native_decide
  obtain ⟨r,m,e⟩ := List.any_eq_true.mp (law i a j b ne)
  have w := beq_iff_eq.mp e
  unfold localTo at kx ⊢
  unfold seeAt at hx hy kx vx ⊢
  by_cases v : k = r
  · subst r;bv_decide
  have d := stripeApart ks m v
  bv_decide

set_option linter.unusedVariables false in
theorem privateMix (p : Valid F) (l : Lin ρ) (al : Aligned F ρ) (ks : k ∈ positions)
    (full : ∀ j ∈ positions, block j ≠ s → ∀ x ∈ wires F, x ∉ stage F →
      usedAt F j x → seeAt j (ρ x) = ρ x)
    (m : g ∈ F) (d : Mixed F ρ s k g) :
    ¬freeMap F ρ g ∧ ∀ j ∈ positions, usedAt F j (val g) → block j = s := by
  obtain ⟨n,i,a,e,u,t,x,h,nx,kx,vx⟩ := d
  constructor
  · intro free
    have z := (of_decide_eq_true free).2
    have eq : ρ (val g) = ρ g.1 ^^^ ρ g.2 := l.linear _ _
    unfold localTo at kx t
    unfold seeAt at kx t vx
    rcases h with rfl|rfl <;> bv_decide
  intro j b uj
  apply Classical.byContradiction;intro ne
  have vy := full j b ne _ (tailVal (List.mem_map_of_mem m)) n uj
  obtain ⟨u1,u2⟩ := p.closed _ m j b uj
  obtain ⟨w1,w2⟩ := parents p m
  have wx : x ∈ wires F := by rcases h with rfl|rfl <;> assumption
  have ux : usedAt F j x := by rcases h with rfl|rfl <;> assumption
  exact t (mixedOverlap a b (fun y => ne (y.symm.trans e)) ks (full j b ne _ wx nx ux) vy kx vx)

/-- The nonzero one-stripe parent requested at a gate with a nonlocal result. -/
def request (F : List Gate) (ρ : Mask → Mask) (s k : Nat) (g : Gate) (y : Mask) :=
  ∃ i ∈ positions, block i = s ∧ usedAt F i (val g) ∧
    ¬localTo k (seeAt i (ρ (val g))) ∧ ∃ x, (x = g.1 ∨ x = g.2) ∧ x ∉ stage F ∧
    localTo k (seeAt i (ρ x)) ∧ seeAt i (ρ x) ≠ 0 ∧ seeAt i (ρ x) = y

theorem requestUnique (p : Valid F) (l : Lin ρ) (al : Aligned F ρ) (m : g ∈ F)
    (r : request F ρ s k g y) (q : request F ρ s k g z) : y = z := by
  obtain ⟨i,a,e,u,t,x,h,nx,kx,_,rfl⟩ := r
  obtain ⟨j,b,f,v,_,w,o,nw,kw,_,rfl⟩ := q
  obtain ⟨u1,u2⟩ := p.closed _ m i a u
  obtain ⟨v1,v2⟩ := p.closed _ m j b v
  obtain ⟨w1,w2⟩ := parents p m
  have agree := al w (by rcases o with rfl|rfl <;> assumption) nw _ a _ b
    (by rcases o with rfl|rfl <;> assumption) (by rcases o with rfl|rfl <;> assumption)
    (e.trans f.symm)
  rw [←agree] at kw ⊢
  have eq : ρ (val g) = ρ g.1 ^^^ ρ g.2 := l.linear _ _
  unfold localTo at kx kw t
  unfold seeAt at kx kw t ⊢
  rcases h with rfl|rfl <;> rcases o with rfl|rfl <;> first | rfl | bv_decide

def wanted (F : List Gate) (ρ : Mask → Mask) (s k : Nat) (g : Gate) : Mask :=
  if h : ∃ y, request F ρ s k g y then Classical.choose h else 0

theorem wantedEq (p : Valid F) (l : Lin ρ) (al : Aligned F ρ) (m : g ∈ F)
    (r : request F ρ s k g y) : wanted F ρ s k g = y := by
  have h : ∃ y, request F ρ s k g y := ⟨_,r⟩
  rw [wanted,dif_pos h]
  exact requestUnique p l al m (Classical.choose_spec h) r

/-- Buy a whole list of requests together. Unit and zero projections are free. -/
theorem buyRequested (ks : k ∈ positions) (b : Build [] P) (L : Word) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (∀ x ∈ L, localTo k x → x ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + max 6 L.length := by
  let U := fun v => v ∈ L.map (nib k) ∧ v ∉ atoms4
  let T := requests (setOfNibs U)
  have sub : T ⊆ L.map (nib k) := fun _ h => ((inSet U _).mp h).1
  have nd : T.Nodup := (show keys.Nodup by decide).filter _
  have bound := subLen nd sub
  rw [List.length_map] at bound
  obtain ⟨Q,c,inc,sup,v⟩ := supplies b ks (noAtoms U (fun _ h => h.2))
  change Bundle.totalCost Q ≤ Bundle.totalCost P + max 6 T.length at v
  refine ⟨Q,c,inc,?_,by omega⟩
  intro x m h
  have eq := spreadEq ks h
  rw [←eq]
  by_cases a : nib k x ∈ atoms4
  · exact inputTop c ((show ∀ j ∈ positions, ∀ u ∈ atoms4, spread j u ∈ (0:Mask)::inputs
      by native_decide) _ ks _ a)
  exact sup _ ((inSet U _).mpr ⟨List.mem_map_of_mem m,a⟩)

/- A nonlocal gate requests at most one nonstage parent, even when two
    groups of the same block use the gate. Reserve one more slot for a target. -/
theorem buyMixAny (p : Valid F) (l : Lin ρ) (al : Aligned F ρ) (ks : k ∈ positions)
    (b : Build [] P) (a : Mask) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (localTo k a → a ∈ top Q) ∧
      (∀ g ∈ F, val g ∉ stage F → ∀ i ∈ positions, block i = s → usedAt F i (val g) →
        ¬localTo k (seeAt i (ρ (val g))) → ∀ x, (x = g.1 ∨ x = g.2) → x ∉ stage F →
        localTo k (seeAt i (ρ x)) → seeAt i (ρ x) ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + max 6 ((mix F ρ s k).length+1) := by
  obtain ⟨Q,c,inc,h,v⟩ := buyRequested ks b (a :: (mix F ρ s k).map (wanted F ρ s k))
  rw [List.length_cons,List.length_map] at v
  refine ⟨Q,c,inc,h _ List.mem_cons_self,?_,v⟩
  intro g m n i u e j t x d nx kx
  by_cases z : seeAt i (ρ x) = 0
  · rw [z];exact List.mem_cons_self
  have y : g ∈ mix F ρ s k := List.mem_filter.mpr ⟨m,decide_eq_true ⟨n,i,u,e,j,t,x,d,nx,kx,z⟩⟩
  have r : request F ρ s k g (seeAt i (ρ x)) := ⟨i,u,e,j,t,x,d,nx,kx,z,rfl⟩
  exact h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,y,wantedEq p l al m r⟩)) kx

set_option linter.unusedVariables false in
theorem buyMix (p : Valid F) (l : Lin ρ) (al : Aligned F ρ) (ks : k ∈ positions)
    (full : ∀ j ∈ positions, block j ≠ s → ∀ x ∈ wires F, x ∉ stage F →
      usedAt F j x → seeAt j (ρ x) = ρ x)
    (b : Build [] P) (a : Mask) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (localTo k a → a ∈ top Q) ∧
      (∀ g ∈ F, val g ∉ stage F → ∀ i ∈ positions, block i = s → usedAt F i (val g) →
        ¬localTo k (seeAt i (ρ (val g))) → ∀ x, (x = g.1 ∨ x = g.2) → x ∉ stage F →
        localTo k (seeAt i (ρ x)) → seeAt i (ρ x) ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + max 6 ((mix F ρ s k).length+1) :=
  buyMixAny (s:=s) p l al ks b a

end
end MC.Cut.Strip.Fold.Triad.Drop
