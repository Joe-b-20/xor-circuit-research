import PortalsCoverage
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

structure Bank (F H : List Gate) (r s t : Nat) : Prop where
  pool : Pool F (shade r s t) H
  ready : ∀ i ∈ positions, ∀ g ∈ F, Reach F (shade r s t) (seeAt i (val g)) →
    seeAt i (val g) ∈ stage H

theorem reserve (p : Valid F) (r s t : Nat) : ∃ H, Bank F H r s t := by
  have aux (L : Word) : ∃ H, Pool F (shade r s t) H ∧
      ∀ x ∈ L, Reach F (shade r s t) x → x ∈ stage H := by
    induction L with
    | nil =>
      obtain ⟨H,y⟩ := startPool p (shade r s t)
      exact ⟨H,y,by simp⟩
    | cons x L ih =>
      obtain ⟨H,y,w⟩ := ih
      by_cases a : Reach F (shade r s t) x
      · obtain ⟨G,m,k,u⟩ := install a y
        refine ⟨G,m,?_⟩
        intro z h b
        rcases List.mem_cons.mp h with rfl|h
        · exact u
        exact k (w _ h b)
      exact ⟨H,y,fun _ h b => w _ ((List.mem_cons.mp h).resolve_left (fun e => a (e ▸ b))) b⟩
  obtain ⟨H,y,w⟩ := aux (positions.flatMap fun i => F.map fun g => seeAt i (val g))
  exact ⟨H,y,fun i a g m => w _ (List.mem_flatMap.mpr ⟨i,a,List.mem_map_of_mem m⟩)⟩

theorem Bank.asPool (b : Bank F H r s t) (p : Valid F) : WithBase F H whole seeAt := by
  have q := ordinary p whole
  refine ⟨?_,q.finish,q.handoff,?_⟩
  · intro i s a x m
    exact List.mem_cons.mpr ((List.mem_cons.mp (q.start i s a x m)).imp_right (fun z => b.pool.cover z))
  intro g w i v a n y z
  exact q.equation _ w _ v a n (fun t => y (b.pool.cover t)) z

def claimed (F : List Gate) (r s t : Nat) (g : Gate) :=
  (usesAt F g).any (dark r s t)
def alone (F : List Gate) (r s t i : Nat) (g : Gate) :=
  !dark r s t i && !claimed F r s t g

def approx (F : List Gate) (D : Mask → Prop) (r s t i : Nat) (I : Word) (x : Mask) :=
  ∃ y ∈ I, Near F D r s t i x y

theorem approx.more (m : approx F D r s t i I x) (l : I ⊆ J) : approx F D r s t i J x :=
  let ⟨y,w,z⟩ := m; ⟨y,l w,z⟩

def Loan (F : List Gate) (r s t i : Nat) (D : Mask → Prop) (I : Word) :=
  ∀ x ∈ wires F, usedAt F i x → x ∉ stage F → dropHigh i → usedAt F (i-1) x →
    approx F D r s t i I x

theorem Profile.share (q : Profile F r s t D) (b : Bank F H r s t) (a : i ∈ positions)
    (v : ¬dark r s t i) (y : 0 :: stage H ⊆ I) (e : Loan F r s t i D I)
    (m : g ∈ F) (u : usedAt F i (val g)) (n : val g ∉ stage F)
    (k : claimed F r s t g) : approx F D r s t i I (val g) := by
  obtain ⟨j,h,d⟩ := List.any_eq_true.mp k
  have z := (List.mem_filter.mp h).1
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  by_cases l : block j = block i
  · have ne : j ≠ i := fun x => v (x ▸ d)
    rcases sameBlock z a ne l with ⟨o,rfl⟩|⟨o,rfl⟩
    · exact e _ w u n o (used h)
    exact (v (darkDown q.fault.left q.fault.right o d)).elim
  have f : block i ≠ r := fun b => l
    ((beq_iff_eq.mp (Bool.and_eq_true_iff.mp d).1).trans b.symm)
  refine ⟨_,y ?_,q.near z d a v w (used h) u n⟩
  by_cases p : seeAt j (val g) = 0
  · exact List.mem_cons.mpr (.inl p)
  exact List.mem_cons_of_mem _ (b.ready j z g m (q.cross d z a l (q.clean a f) w (used h) u p))

end
end MC.Cut.Strip.Portals
