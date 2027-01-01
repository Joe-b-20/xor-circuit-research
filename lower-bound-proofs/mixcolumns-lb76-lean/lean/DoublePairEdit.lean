import DoublePairSources
namespace MC.Cut.Strip.Fold.Triad.Both
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r w : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {a b : Spot}
def cut (F : List Gate) (X Y : Mask) (g : Gate) (x : Mask) : Prop :=
  base F X Y x ∧ ¬Fits F (val g) x

def edge (F : List Gate) (X Y : Mask) (ρ : Mask → Mask) (g : Gate) (x : Mask) :=
  if cut F X Y g x then 0 else ρ x

def merge (F : List Gate) (X Y : Mask) (ρ : Mask → Mask) (g : Gate) :=
  edge F X Y ρ g g.1 ^^^ edge F X Y ρ g g.2

structure Rewrite (F : List Gate) (X Y : Mask) (ρ : Mask → Mask) : Prop where
  stable : ∀ x, base F X Y x → ρ x = x
  rule : ∀ g ∈ F, ¬base F X Y (val g) → ρ (val g) = merge F X Y ρ g

theorem rewriteExists (p : Valid F) : ∃ ρ, Rewrite F X Y ρ := by
  suffices ∀ G : List Gate, Fresh G → wellFormed G →
      ∃ ρ : Mask → Mask, (∀ x, base F X Y x → ρ x = x) ∧
        ∀ g ∈ G, ¬base F X Y (val g) → ρ (val g) = merge F X Y ρ g by
    obtain ⟨ρ,k,h⟩ := this _ p.fr p.ok.1
    exact ⟨ρ,k,h⟩
  intro G
  induction G with
  | nil => exact fun _ _ => ⟨id,fun _ _ => rfl,by simp⟩
  | cons g G ih =>
    intro fr w
    obtain ⟨⟨a,b⟩,wf⟩ := wf_cons.mp w
    obtain ⟨ρ,k,h⟩ := ih fr.2 wf
    by_cases n : base F X Y (val g)
    · refine ⟨ρ,k,?_⟩
      intro t m u;rcases List.mem_cons.mp m with rfl|m
      · exact (u n).elim
      exact h _ m u
    let τ := fun x => if x = val g then merge F X Y ρ g else ρ x
    have e (x) (m : x ∈ wires G) : τ x = ρ x := if_neg (fun (l : x = val g) => fr.1 (l ▸ m))
    have j (t : Gate) (l : t.1 ∈ wires G) (r : t.2 ∈ wires G) : merge F X Y τ t = merge F X Y ρ t := by
      simp only [merge,edge,e _ l,e _ r]
    refine ⟨τ,fun x m => (if_neg (fun (u : x = val g) => n (u ▸ m)) : τ x = ρ x).trans (k _ m),?_⟩
    intro t m u
    rcases List.mem_cons.mp m with rfl|m
    · rw [j _ a b];exact if_pos rfl
    rw [e _ (tailVal (List.mem_map_of_mem m)),h _ m u,j _ (allWires wf m (by simp [eqn]))
      (allWires wf m (by simp [eqn]))]

theorem Rewrite.fits (p : Valid F) (e : Rewrite F X Y ρ) (w : x ∈ wires F)
    (n : ¬base F X Y x) : Fits F x (ρ x) := by
  let P := fun x => ¬base F X Y x → Fits F x (ρ x)
  suffices P x from this n
  apply ancestors (P:=P) p.ok.1 _ _ w
  · exact fun y m _ b => (b (.inl ((stageInfo p.fr).1 m))).elim
  intro g m l h o i s u
  obtain ⟨a,b⟩ := p.closed _ m _ s u
  have f (x) (d : P x) (v : usedAt F i x) : seeAt i (edge F X Y ρ g x) = edge F X Y ρ g x := by
    unfold edge;split
    · simp [seeAt]
    next q =>
      by_cases z : base F X Y x
      · rw [e.stable _ z];exact (Classical.byContradiction (fun k => q ⟨z,k⟩) :
          Fits F (val g) x) _ s u
      exact d z _ s v
  have l1 := f _ l a;have l2 := f _ h b
  rw [e.rule g m o,merge];unfold seeAt at l1 l2 ⊢;bv_decide

def skipGate (F : List Gate) (X Y : Mask) (ρ : Mask → Mask) (g : Gate) :=
  decide (¬base F X Y (val g) ∧ (edge F X Y ρ g g.1 = 0 ∨ edge F X Y ρ g g.2 = 0))

def save (F : List Gate) (X Y : Mask) (ρ : Mask → Mask) := (F.filter (skipGate F X Y ρ)).length

def Ready (F : List Gate) (X Y : Mask) (P : Bundle.Plan) (ρ : Mask → Mask) (x : Mask) :=
  ¬base F X Y x → Have F P x (ρ x)

theorem Source.haveAt (q : Source F X u v) (d : Supplied P X) (h : Fits F z X) :
    Have F P z X := by
  refine ⟨fun i s y => d _ s (h _ s y),?_⟩
  intro i s j t x y ne
  exact (ne (q.unique s t (h _ s x) (h _ t y))).elim

theorem Rewrite.next (q : Data F X Y) (e : Rewrite F X Y ρ) (b : Build F P)
    (sx : Supplied P X) (sy : Supplied P Y) (m : g ∈ F) (n : ¬base F X Y (val g))
    (l : Ready F X Y P ρ g.1) (h : Ready F X Y P ρ g.2) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Have F Q (val g) (ρ (val g)) ∧
      Bundle.totalCost Q + (if skipGate F X Y ρ g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  have a (x) (k : Ready F X Y P ρ x) (d : ∀ i ∈ positions, usedAt F i (val g) → usedAt F i x) :
      Have F P (val g) (edge F X Y ρ g x) := by
    unfold edge;split
    · exact .base List.mem_cons_self
    next c =>
      by_cases o : base F X Y x
      · rw [e.stable _ o]
        have t : Fits F (val g) x := Classical.byContradiction fun w => c ⟨o,w⟩
        rcases o with st|rfl|rfl
        · exact .base (List.mem_cons_of_mem _ (b.cover st))
        · obtain ⟨_,_,w⟩ := q.sx;exact w.haveAt sx t
        obtain ⟨_,_,w⟩ := q.sy;exact w.haveAt sy t
      exact (k o).sub d
  have u := a _ l fun _ s v => (q.ok.closed _ m _ s v).1
  have v := a _ h fun _ s v => (q.ok.closed _ m _ s v).2
  have eq := e.rule _ m n
  by_cases o : skipGate F X Y ρ g
  · refine ⟨P,b,stays _,?_,by simp [o]⟩
    rcases (of_decide_eq_true o).2 with d|d
    · simpa [eq,merge,d] using v
    simpa [eq,merge,d] using u
  have f := e.fits q.ok (tailVal (List.mem_map_of_mem m)) n
  rw [eq] at f ⊢
  obtain ⟨Q,w,z,c,t⟩ := b.step u v f
  exact ⟨Q,w,z,c,by rw [if_neg o,Nat.add_zero];exact t⟩

theorem Rewrite.prefix (q : Data F X Y) (e : Rewrite F X Y ρ)
    (w : wellFormed G) (sub : G ⊆ F) :
    ∃ P, Build F P ∧ Supplied P X ∧ Supplied P Y ∧ (∀ x ∈ wires G, Ready F X Y P ρ x) ∧
    Bundle.totalCost P + (G.filter (skipGate F X Y ρ)).length +
      (G.filter (fun g => decide (base F X Y (val g)))).length ≤ kept F + 2 + G.length := by
  induction G with
  | nil =>
    obtain ⟨P,b,z⟩ := beginBuild q.ok
    obtain ⟨_,_,u⟩ := q.sx
    obtain ⟨_,_,v⟩ := q.sy
    obtain ⟨Q,c,_,s,r⟩ := u.provide b
    obtain ⟨R,d,a,t,w⟩ := v.provide c
    exact ⟨R,d,s.up a,t,fun _ m o => (o (.inl ((stageInfo q.ok.fr).1 m))).elim,by simp;omega⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨P,b,sx,sy,a,d⟩ := ih o s
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases n : base F X Y (val g)
    · have y : ¬skipGate F X Y ρ g := by simp [skipGate,n]
      refine ⟨P,b,sx,sy,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact fun f => (f n).elim
        exact a _ z
      rw [if_neg y,if_pos (decide_eq_true n),List.length_cons];omega
    obtain ⟨Q,c,h,k,z⟩ := e.next q b sx sy m n (a _ u) (a _ v)
    refine ⟨Q,c,sx.up h,sy.up h,?_,?_⟩
    · intro x f;rcases List.mem_cons.mp f with rfl|f
      · exact fun _ => k
      exact fun o => (a _ f o).more h
    rw [if_neg (fun y => n (of_decide_eq_true y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at z ⊢ <;> omega

theorem Data.count (q : Data F X Y) :
    kept F + 2 ≤ (F.filter (fun g => decide (base F X Y (val g)))).length := by
  obtain ⟨g,m,e,_⟩ := q.origin X (.inl rfl)
  obtain ⟨h,n,f,_⟩ := q.origin Y (.inr rfl)
  obtain ⟨_,_,x⟩ := q.sx
  obtain ⟨_,_,y⟩ := q.sy
  have ne : g ≠ h := fun eq => q.ne (e.symm.trans ((congrArg val eq).trans f))
  let T := F.filter (fun g => (stage F).contains (val g))
  have d : (g :: h :: T).Nodup := by
    have t : T.Nodup := (gatesND q.ok.fr).filter _
    simp [List.nodup_cons,t,ne]
    simp [T,e,f,x.out,y.out]
  change (g :: h :: T).length ≤ _
  apply subLen d
  intro k o
  rcases List.mem_cons.mp o with rfl|o
  · exact List.mem_filter.mpr ⟨m,decide_eq_true (.inr (.inl e))⟩
  rcases List.mem_cons.mp o with rfl|o
  · exact List.mem_filter.mpr ⟨n,decide_eq_true (.inr (.inr f))⟩
  obtain ⟨i,j⟩ := List.mem_filter.mp o
  exact List.mem_filter.mpr ⟨i,decide_eq_true (.inl (List.contains_iff_mem.mp j))⟩

theorem Rewrite.allocation (q : Data F X Y) (e : Rewrite F X Y ρ) :
    ∃ P, Build F P ∧ Supplied P X ∧ Supplied P Y ∧ (∀ x ∈ wires F, Ready F X Y P ρ x) ∧
    Bundle.totalCost P + save F X Y ρ ≤ F.length := by
  obtain ⟨P,b,s,t,w,h⟩ := e.prefix q q.ok.ok.1 (List.Subset.refl _)
  have k := q.count
  exact ⟨P,b,s,t,w,by unfold save;omega⟩
end
end MC.Cut.Strip.Fold.Triad.Both
