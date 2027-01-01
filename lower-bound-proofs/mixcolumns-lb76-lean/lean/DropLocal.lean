import DropBatch
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

/-- An image already in the new stage needs no additional production. -/
def stocked (F : List Gate) (ρ : Mask → Mask) (x : Mask) :=
  ρ x = 0 ∨ ∃ y ∈ stage F, ρ x = ρ y

/-- A set of intermediate values that can be built once in the stage.
    A collision with a projected stage value ends the dependency. -/
def Admissible (F : List Gate) (ρ : Mask → Mask) (C : Mask → Prop) :=
  ∀ g ∈ F, C (val g) → ¬stocked F ρ (val g) →
    singleLane (ρ (val g)) ∧ (C g.1 ∨ stocked F ρ g.1) ∧ (C g.2 ∨ stocked F ρ g.2)

def carryOK (F : List Gate) (ρ : Mask → Mask) (x : Mask) (i : Nat) :=
  dropHigh i ∧ usedAt F (i-1) x ∧ ρ x &&& stripe i = 0

def needs (F : List Gate) (ρ : Mask → Mask) (x : Mask) :=
  positions.filter fun i => decide (usedAt F i x ∧ ¬carryOK F ρ x i)

def debit (F : List Gate) (ρ : Mask → Mask) (C : Mask → Prop) (g : Gate) :=
  if stocked F ρ (val g) ∨ freeMap F ρ g then 0
  else if C (val g) then 1 else (needs F ρ (val g)).length

variable {C : Mask → Prop} {L : List Nat}

theorem stockedTop (h : Images F P ρ) (m : stocked F ρ x) : ρ x ∈ top P := by
  rcases m with e|⟨y,a,e⟩
  · rw [e];exact List.mem_cons_self
  rw [e];exact h _ a

structure Ready (F : List Gate) (ρ : Mask → Mask) (C : Mask → Prop) (P : Bundle.Plan) (x : Mask) : Prop where
  base : C x → ρ x ∈ top P
  loc : ∀ i ∈ positions, usedAt F i x → ρ x ∈ Bundle.stock P i

theorem supplyTop (m : ρ x ∈ top P) : Ready F ρ C P x := ⟨fun _ => m,fun _ _ _ => here _ _ m⟩

theorem Ready.more (q : Ready F ρ C P x) (e : Extends P Q) : Ready F ρ C Q x :=
  ⟨fun v => e.base (q.base v),fun i s u => e.store i (q.loc i s u)⟩

theorem repeatLocal (b : Build [] P) (pos : L ⊆ positions)
    (u : ∀ i ∈ L, x ∈ Bundle.stock P i) (v : ∀ i ∈ L, y ∈ Bundle.stock P i) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ (∀ i ∈ L, x ^^^ y ∈ Bundle.stock Q i) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + L.length := by
  induction L with
  | nil => exact ⟨P,b,stays _,by simp,by simp⟩
  | cons i L ih =>
    obtain ⟨s,d⟩ := List.cons_subset.mp pos
    obtain ⟨Q,c,e,h,k⟩ := ih d (fun _ m => u _ (List.mem_cons_of_mem _ m))
      (fun _ m => v _ (List.mem_cons_of_mem _ m))
    obtain ⟨R,t,r,z,fee⟩ := c.extendAt s (e.store i (u _ List.mem_cons_self))
      (e.store i (v _ List.mem_cons_self))
    refine ⟨R,t,grow e r,?_,by rw [List.length_cons];omega⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|w
    · exact z
    exact r.store j (h j w)

theorem localStep (p : Valid F) (lin : Lin ρ) (q : Admissible F ρ C) (b : Build [] P)
    (im : Images F P ρ) (m : g ∈ F) (l : Ready F ρ C P g.1) (h : Ready F ρ C P g.2) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ Ready F ρ C Q (val g) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + debit F ρ C g := by
  have eq : ρ (val g) = ρ g.1 ^^^ ρ g.2 := lin.linear _ _
  by_cases yes : stocked F ρ (val g)
  · exact ⟨P,b,stays _,supplyTop (stockedTop im yes),by omega⟩
  have gl (pub : C (val g)) : singleLane (ρ (val g)) ∧ ρ g.1 ∈ top P ∧ ρ g.2 ∈ top P := by
    obtain ⟨a,u,v⟩ := q _ m pub yes
    exact ⟨a,u.elim l.base (stockedTop im),v.elim h.base (stockedTop im)⟩
  have loc (i) (s : i ∈ positions) (u : usedAt F i (val g)) :
      ρ g.1 ∈ Bundle.stock P i ∧ ρ g.2 ∈ Bundle.stock P i :=
    ⟨l.loc _ s (p.closed _ m _ s u).1,h.loc _ s (p.closed _ m _ s u).2⟩
  by_cases free : freeMap F ρ g
  · have same : ρ (val g) = ρ g.1 ∨ ρ (val g) = ρ g.2 := by
      rcases (of_decide_eq_true free).2 with y|y|y
      · exact .inr (by simp [eq,y])
      · exact .inl (by simp [eq,y])
      exact (yes (.inl y)).elim
    refine ⟨P,b,stays _,⟨?_,?_⟩,by omega⟩
    · intro pub
      rcases same with k|k
      · rw [k];exact (gl pub).2.1
      rw [k];exact (gl pub).2.2
    intro i s u
    rcases same with k|k
    · rw [k];exact (loc i s u).1
    rw [k];exact (loc i s u).2
  unfold debit;rw [if_neg (not_or.mpr ⟨yes,free⟩)]
  by_cases pub : C (val g)
  · obtain ⟨a,u,v⟩ := gl pub
    rw [eq] at a
    obtain ⟨Q,c,e,z,n⟩ := b.extendBase u v a
    exact ⟨Q,c,e,supplyTop (eq.symm ▸ z),by rwa [if_pos pub]⟩
  have mem (i) : i ∈ needs F ρ (val g) ↔ i ∈ positions ∧ usedAt F i (val g) ∧ ¬carryOK F ρ (val g) i := by
    simp only [needs,List.mem_filter,decide_eq_true_eq]
  obtain ⟨Q,c,e,z,n⟩ := repeatLocal (x:=ρ g.1) (y:=ρ g.2) (L:=needs F ρ (val g)) b
    (fun _ u => ((mem _).mp u).1)
    (fun _ u => (loc _ ((mem _).mp u).1 ((mem _).mp u).2.1).1)
    (fun _ u => (loc _ ((mem _).mp u).1 ((mem _).mp u).2.1).2)
  rw [←eq] at z
  refine ⟨Q,c,e,⟨fun a => (pub a).elim,?_⟩,by rwa [if_neg pub]⟩
  intro i s u
  by_cases a : carryOK F ρ (val g) i
  · obtain ⟨d,v,k⟩ := a
    have prev := prevPlain d
    have w := z (i-1) ((mem _).mpr ⟨prev.2,v,fun f => prev.1 f.1⟩)
    exact List.mem_append_right _ (borrowStock Q d w k)
  exact z i ((mem _).mpr ⟨s,u,a⟩)


theorem localRun (p : Valid F) (lin : Lin ρ) (q : Admissible F ρ C) (b : Build [] P)
    (im : Images F P ρ) (wf : wellFormed G) (sub : G ⊆ F) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (∀ x ∈ wires G, Ready F ρ C Q x) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + (G.map (debit F ρ C)).sum := by
  induction G with
  | nil =>
    exact ⟨P,b,List.Subset.refl _,fun _ m => supplyTop (im _ ((stageInfo p.fr).1 m)),by simp⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp wf
    obtain ⟨m,sb⟩ := List.cons_subset.mp sub
    obtain ⟨R,c,inc,h,d⟩ := ih o sb
    obtain ⟨Q,w,e,y,fee⟩ := localStep p lin q c (fun _ h => inc (im _ h)) m (h _ u) (h _ v)
    refine ⟨Q,w,List.Subset.trans inc e.base,?_,by rw [List.map_cons,List.sum_cons];omega⟩
    intro x f;rcases List.mem_cons.mp f with rfl|f
    · exact y
    exact (h _ f).more e

def credit (F : List Gate) (ρ : Mask → Mask) (g : Gate) :=
  decide (val g ∉ stage F ∧ (stocked F ρ (val g) ∨ freeMap F ρ g))

def residual (F : List Gate) (ρ : Mask → Mask) (C : Mask → Prop) :=
  (F.map fun g => debit F ρ C g - 1).sum

theorem ledger (F : List Gate) (ρ : Mask → Mask) (C : Mask → Prop) :
    kept F + (F.map (debit F ρ C)).sum + (F.filter (credit F ρ)).length ≤
      F.length + residual F ρ C := by
  suffices ∀ G : List Gate,
      (G.filter (fun g => (stage F).contains (val g))).length + (G.map (debit F ρ C)).sum +
      (G.filter (credit F ρ)).length ≤ G.length + (G.map fun g => debit F ρ C g - 1).sum from this F
  intro G;induction G with
  | nil => simp
  | cons g G ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,
      List.map_cons,List.sum_cons]
    by_cases s : val g ∈ stage F
    · have v : debit F ρ C g = 0 := if_pos (.inl (.inr ⟨_,s,rfl⟩))
      have n : ¬credit F ρ g := fun k => (of_decide_eq_true k).1 s
      rw [if_pos (List.contains_iff_mem.mpr s),if_neg n,List.length_cons,v];omega
    rw [if_neg (mt List.contains_iff_mem.mp s)]
    split
    · rename_i z
      have v : debit F ρ C g = 0 := if_pos (of_decide_eq_true z).2
      rw [v,List.length_cons];omega
    omega

theorem Batch.residualBound {n : Nat} (d : Batch F L ρ n) (floor : Floor88)
    (p : Valid F) (q : Admissible F ρ C) :
    88 + (F.filter (credit F ρ)).length ≤ F.length + n + residual F ρ C := by
  obtain ⟨P,b,im,fix,c⟩ := d.ready p
  obtain ⟨Q,t,e,h,cost⟩ := localRun p d.lin q b im p.ok.1 (List.Subset.refl _)
  have paid : Paid Q ρ := by
    intro i a x m
    exact (h _ (p.ok.2 _ (RankEdit.over i a m))).loc _ a (selected m)
  obtain ⟨S,u,r⟩ := fix Q t e paid
  have := floor u
  have := ledger F ρ C;omega

theorem arbitrarySharing {M : List (Nat × Mask)} (floor : Floor88) (p : Valid F) (r : Roster F M) :
    ∃ ρ, Lin ρ ∧ (∀ w ∈ M, ρ w.2 = 0) ∧ ∀ C, Admissible F ρ C →
      88 + (F.filter (credit F ρ)).length ≤ F.length + 5*M.length + residual F ρ C := by
  obtain ⟨ρ,b,h⟩ := r.batch p
  exact ⟨ρ,b.lin,h,fun _ q => b.residualBound floor p q⟩

end
end MC.Cut.Strip.Fold.Triad.Drop
