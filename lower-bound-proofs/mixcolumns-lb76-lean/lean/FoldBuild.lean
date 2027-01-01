import FoldCount
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
theorem Net.base (q : Net F r t W) (b : Build F P) (m : x ∈ stage F) :
    erase t x ∈ top P := by
  have k : erase t x = 0 ∨ erase t x = x := by
    by_cases z : x &&& stripe t = 0
    · right;unfold erase;bv_decide
    have a : nib t x ≠ 0 := by
      intro y;apply z
      simpa using MC.Cut.extract _ q.prof.fault.left x 0 (y.trans (nib0 t).symm)
    have v := (stageInfo q.prof.ok.fr).2.2.1 _ m _ q.prof.fault.left a
    left;unfold localTo at v;unfold erase;bv_decide
  exact List.mem_cons.mpr (k.imp_right fun (h : erase t x = x) => by rw [h];exact b.cover m)

theorem Net.extend (q : Net F r t W) (f : ¬Forked F r) (b : Build F P)
    (l : targets F r t ⊆ top P) (w : wellFormed G) (a : G ⊆ F) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧
      (∀ x ∈ wires G, fixed F r t x → x ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + (stableGates F r t G).length := by
  induction G with
  | nil =>
    exact ⟨P,b,List.Subset.refl _,fun _ m z => (z.1.1 ((stageInfo q.prof.ok.fr).1 m)).elim,by
      simp [stableGates]⟩
  | cons g G ih =>
    obtain ⟨⟨x1,x2⟩,u⟩ := wf_cons.mp w
    obtain ⟨m,s⟩ := List.cons_subset.mp a
    obtain ⟨R,e,k,y,z⟩ := ih u s
    rw [stableGates,List.filter_cons]
    change Bundle.totalCost R ≤ Bundle.totalCost P +
      (G.filter (fun h => decide (fixed F r t (val h)))).length at z
    by_cases c : fixed F r t (val g)
    · obtain ⟨i,o,d⟩ := q.locate m c.1
      have aux (x) (v : x ∈ wires G) (a1 : x = g.1 ∨ x = g.2) : erase t x ∈ top R := by
        by_cases n : x ∈ stage F
        · exact q.base e n
        have a2 := q.back m c.1 n a1
        by_cases a3 : erase t x = x
        · rw [a3];exact y _ v ⟨a2,a3⟩
        obtain ⟨h,j,rfl⟩ := List.mem_map.mp ((List.mem_append.mp v).resolve_right fun u =>
          n ((stageInfo q.prof.ok.fr).1 u))
        exact k (l (q.last f (s j) ⟨a2,a3⟩ m o d a1 (fun l => l.2 c.2)))
      have eq : erase t g.1 ^^^ erase t g.2 = val g := by
        have h := c.2;unfold erase val at h ⊢;bv_decide
      have v := q.pure (tailVal (List.mem_map_of_mem m)) c.1
      rw [c.2,←eq] at v
      obtain ⟨Q,u,k1,h,d1⟩ := e.extendBase (aux _ x1 (.inl rfl)) (aux _ x2 (.inr rfl)) v
      rw [eq] at h
      refine ⟨Q,u,fun _ n => k1.base (k n),?_,?_⟩
      · intro x j v;rcases List.mem_cons.mp j with rfl|j
        · exact h
        exact k1.base (y _ j v)
      rw [if_pos (decide_eq_true c),List.length_cons];omega
    refine ⟨R,e,k,?_,by rw [if_neg (fun h => c (of_decide_eq_true h))];exact z⟩
    intro x j v;rcases List.mem_cons.mp j with rfl|j
    · exact (c v).elim
    exact y _ j v

theorem Net.boundary (q : Net F r t W) (f : ¬Forked F r) (b : Build F P)
    (l : targets F r t ⊆ top P) (y : ∀ x ∈ wires F, fixed F r t x → x ∈ top P) :
    BoundarySupply F P.root (cut F r t) := by
  refine ⟨b.cover,?_,?_⟩
  · rintro i s x m ⟨a,e⟩
    have h := q.pure (q.prof.ok.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)) a
    rw [←e] at h;exact (Ripple.outputFacts s).2.2 _ m (singleOK h)
  rintro g m i u n x k ⟨a,e⟩
  obtain ⟨u1,u2⟩ := parents q.prof.ok m
  have w : x ∈ wires F := by rcases k with rfl|rfl <;> assumption
  by_cases d : erase t x = x
  · rw [e,d];exact y _ w ⟨a,d⟩
  have s := (List.mem_filter.mp u).1
  have k1 := q.prof.ok.closed _ m _ s (used u)
  have o : usedAt F i x := k.elim (fun h => h.symm ▸ k1.1) (fun h => h.symm ▸ k1.2)
  have j : block i = r := Classical.byContradiction fun z =>
    d (e.symm.trans (q.light s z w a.1 o))
  have z : ¬splitAtMask F r t (val g) := fun v =>
    n ⟨v.1,q.mask s j (tailVal (List.mem_map_of_mem m)) (nonstage u) (used u)⟩
  obtain ⟨h,v,rfl⟩ := List.mem_map.mp ((List.mem_append.mp w).resolve_right fun u =>
    a.1 ((stageInfo q.prof.ok.fr).1 u))
  rw [e];exact l (q.last f v ⟨a,d⟩ m u j k z)

/-- Every endpoint program gives a physical lower bound. Gates shared at
their full value are bought once in the common stage. -/
theorem Net.price (q : Net F r t W) (f : ¬Forked F r) (b : Build F P)
    (l : targets F r t ⊆ top P) (cost : Bundle.totalCost P ≤ kept F + i) :
    88 ≤ F.length + i := by
  obtain ⟨Q,c,k,y,z⟩ := q.extend f b l q.prof.ok.ok.1 (List.Subset.refl _)
  have h := (q.boundary f c (l.trans k) y).price q.prof.ok c.wf c.fr
  have e := splitCount F (cut F r t)
  have a := q.inject
  unfold Bundle.totalCost at *
  omega

end
end MC.Cut.Strip.Fold
