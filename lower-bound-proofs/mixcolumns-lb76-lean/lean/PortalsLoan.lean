import PortalsRepair
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}

theorem borrowStock (P : Bundle.Plan) (d : dropHigh i) (m : x ∈ Bundle.stock P (i-1))
    (l : x &&& stripe i = 0) : x ∈ Bundle.supply P i := by
  by_cases z : x = 0
  · subst x;exact List.mem_cons_self
  rw [Bundle.stock,Bundle.plain _ (prevPlain d).1] at m
  apply List.mem_cons_of_mem
  apply List.mem_append.mpr;right
  rw [Bundle.carry,if_pos d]
  exact List.mem_filter.mpr ⟨List.mem_append.mpr ((List.mem_append.mp m).imp_right
    (fun b => (List.mem_cons.mp b).resolve_left z)),beq_iff_eq.mpr l⟩

theorem Profile.lend (q : Profile F r s t D) (a : i ∈ positions)
    (v : ¬dark r s t i) (d : dropHigh i)
    (w : Made F P.root r s t D (i-1) (Bundle.supply P (i-1)) (P.run (i-1))) :
    Loan F r s t i D (Bundle.supply P i) := by
  intro x m u n _ b
  have l := (prevPlain d).2
  have h := w.held x m b n
  have e : Lens.window (i-1) &&& stripe i = 0 := by
    have y : i=1 ∨ i=4 := by simpa [dropHigh] using d
    rcases y with rfl|rfl <;> decide
  split at h
  next k =>
    exact ⟨_,borrowStock P d (x:=seeAt (i-1) x) h (by unfold seeAt;bv_decide),
      q.near l k a v m b u n⟩
  next k =>
    obtain ⟨z,f,c⟩ := h
    have h := q.clear l k m b n
    have y : seeAt (i-1) z = z := by
      by_cases o : x = z
      · rwa [←o]
      have y := q.fault.on l c.1 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (c.2 o)).1).1
      unfold seeAt at h y ⊢;bv_decide
    refine ⟨z,borrowStock P d f (by unfold seeAt at y;bv_decide),c.1,?_⟩
    exact fun g => openUp (firstArrival q.ok q.focus).1 q.fault.left q.fault.right d (c.2 g)

theorem Profile.paint (q : Profile F r s t D) (b : Bank F H r s t) (a : i ∈ positions)
    (o : dark r s t i) :
    Made F H r s t D i (Bundle.supply (model F H) i) ((model F H).run i) := by
  have p := Flow.baseOK q.ok b.pool.wf b.pool.fr (b.asPool q.ok)
  refine ⟨p.ready _ a,p.out _ a,?_,?_⟩
  · have eq : tax F H (shade r s t) i = tax F H seeAt i :=
      funext fun _ => q.shadeTax o
    simp only [rate,model,Flow.build,runInk,List.length_map,Trail.rates,eq];omega
  intro x m u _
  rw [if_pos o]
  have k := b.asPool q.ok
  exact (Flow.run q.ok k a (Flow.ready q.ok k a) (List.Subset.refl _) q.ok.ok.1).2 x m u

theorem starters (P : Bundle.Plan) (i : Nat) : 0::stage P.root ⊆ Bundle.supply P i := by
  intro x m;rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_append_left _ m)

theorem Profile.beginPlan (q : Profile F r s t D) (b : Bank F H r s t) :
    ∃ P : Bundle.Plan, P.root = H ∧ (∀ i, dark r s t i → P.run i = (model F H).run i) ∧
      ∀ i ∈ positions, ¬dropHigh i → Made F H r s t D i (Bundle.supply P i) (P.run i) := by
  have aux (i : Nat) : ∃ K, (dark r s t i → K = (model F H).run i) ∧
      (i ∈ positions → ¬dropHigh i → Made F H r s t D i (0::stage H) K) := by
    by_cases d : dark r s t i
    · refine ⟨_,fun _ => rfl,?_⟩
      intro a n
      have h := q.paint b a d
      rw [Bundle.plain _ n] at h;exact h
    by_cases y : i ∈ positions ∧ ¬dropHigh i
    · obtain ⟨K,l⟩ := q.lit b y.1 d (List.Subset.refl _)
        (fun _ _ _ _ v => (y.2 v).elim)
      exact ⟨K,fun v => (d v).elim,fun _ _ => l⟩
    exact ⟨[],fun v => (d v).elim,fun a k => (y ⟨a,k⟩).elim⟩
  refine ⟨⟨H,fun i => Classical.choose (aux i)⟩,rfl,fun i => (Classical.choose_spec (aux i)).1,?_⟩
  intro i a n
  rw [Bundle.plain _ n];exact (Classical.choose_spec (aux i)).2 a n

end
end MC.Cut.Strip.Portals
