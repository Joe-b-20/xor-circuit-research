import DropRun
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

theorem step (q : Rules F ρ A V D) (s : Supply F ρ A V P)
    (b : Build [] P) (m : g ∈ F) (n : val g ∉ stage F)
    (l : InHand F ρ A V P g.1) (h : InHand F ρ A V P g.2) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ InHand F ρ A V Q (val g) ∧
      Bundle.totalCost Q + (if D g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  have eq (i) : V i (val g) = V i g.1 ^^^ V i g.2 := q.add i _ _
  have offer (i) (u : A i (val g)) (x) (d : x = g.1 ∨ x = g.2) (w : InHand F ρ A V P x) :
      V i x ∈ Bundle.stock P i := by
    by_cases c : A i x
    · exact w.get _ c
    apply Harbor.here
    by_cases j : x ∈ stage F
    · exact s.stageAt _ j _ (q.use u).1
    exact s.off _ m n _ u _ d j c
  by_cases c : ∃ i j, A i (val g) ∧ A j (val g) ∧ block i ≠ block j
  · obtain ⟨i,j,u,v,d⟩ := c
    have all (r) (a : A r (val g)) : V r (val g) = ρ (val g) := by
      by_cases z : block r = block i
      · exact q.pair a v (fun e => d (z.symm.trans e))
      exact q.pair a u z
    have held (Q : Bundle.Plan) (w : ρ (val g) ∈ top Q) : InHand F ρ A V Q (val g) :=
      ⟨fun _ a => here _ _ ((all _ a).symm ▸ w),fun _ _ _ _ _ => w⟩
    have buy : ∃ r, A r (val g) ∧ V r g.1 ∈ top P ∧ V r g.2 ∈ top P := by
      rcases jointStep q s m n u v d l h with a|a
      · exact ⟨_,u,a⟩
      exact ⟨_,v,a⟩
    obtain ⟨r,w,p1,p2⟩ := buy
    have y := all _ w
    by_cases f : D g
    · refine ⟨P,b,stays _,held _ ?_,by simp [f]⟩
      rw [←y]
      rcases (q.free m f).2 _ w with e|e|e
      · simpa [eq,e] using p2
      · simpa [eq,e] using p1
      rw [e];exact List.mem_cons_self
    have fit {j} (a : A j (val g)) : seeAt j (ρ (val g)) = ρ (val g) := by
      rw [← all _ a];exact q.inside _ (q.use a).1 _
    have pure := Flow.overlap (q.use u).1 (q.use v).1 d (fit v)
    rw [fit u,←y,eq] at pure
    obtain ⟨Q,t,e,z,k⟩ := b.extendBase p1 p2 pure
    refine ⟨Q,t,e,held _ ?_,by simpa [f] using k⟩
    rw [←y,eq];exact z
  have same : ∀ i j, A i (val g) → A j (val g) → block i = block j :=
    fun _ _ u v => Classical.byContradiction fun d => c ⟨_,_,u,v,d⟩
  have localOnly (Q : Bundle.Plan) (w : ∀ i, A i (val g) → V i (val g) ∈ Bundle.stock Q i) :
      InHand F ρ A V Q (val g) := ⟨w,fun _ _ u v d => (d (same _ _ u v)).elim⟩
  by_cases f : D g
  · refine ⟨P,b,stays _,localOnly _ ?_,by simp [f]⟩
    intro i u
    rcases (q.free m f).2 _ u with e|e|e
    · simpa [eq,e] using offer i u _ (.inr rfl) h
    · simpa [eq,e] using offer i u _ (.inl rfl) l
    rw [e];exact here _ _ List.mem_cons_self
  rw [if_neg f]
  by_cases some : ∃ i, A i (val g)
  · obtain ⟨i,u,r⟩ := first q some same
    obtain ⟨Q,w,z,t1,a⟩ := b.extendAt (q.use u).1 (offer i u _ (.inl rfl) l) (offer i u _ (.inr rfl) h)
    rw [←eq] at t1
    refine ⟨Q,w,z,localOnly _ ?_,a⟩
    intro j v
    rw [←q.same (tailVal (List.mem_map_of_mem m)) n u v (same _ _ u v)]
    rcases r _ v with rfl|⟨o,rfl⟩
    · exact t1
    have ij : j = 1 ∨ j = 4 := by simpa [dropHigh] using o
    have e : Lens.window (j-1) &&& stripe j = 0 := by rcases ij with rfl|rfl <;> decide
    have on := q.inside _ (q.use u).1 (val g)
    exact List.mem_append_right _ (borrowStock Q o t1 (by unfold seeAt at on;bv_decide))
  exact ⟨P,b,stays _,localOnly _ (fun _ a => (some ⟨_,a⟩).elim),by omega⟩

theorem run (q : Rules F ρ A V D) (s : Supply F ρ A V P)
    (b : Build [] P) (w : wellFormed G) (sub : G ⊆ F) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (∀ x ∈ wires G, InHand F ρ A V Q x) ∧
    Bundle.totalCost Q + (G.filter D).length +
      (G.filter (fun g => (stage F).contains (val g))).length ≤ Bundle.totalCost P + G.length := by
  induction G with
  | nil => exact ⟨P,b,List.Subset.refl _,fun _ m => s.base q ((stageInfo q.ok.fr).1 m),by simp⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,sb⟩ := List.cons_subset.mp sub
    obtain ⟨R,c,inc,h,d⟩ := ih o sb
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases n : val g ∈ stage F
    · have y : ¬D g := fun f => (q.free m f).1 n
      refine ⟨R,c,inc,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact (s.grow inc).base q n
        exact h _ z
      rw [if_neg y,if_pos (List.contains_iff_mem.mpr n),List.length_cons];omega
    obtain ⟨Q,c1,z,k,r⟩ := step q (s.grow inc) c m n (h _ u) (h _ v)
    refine ⟨Q,c1,inc.trans z.base,?_,?_⟩
    · intro x j;rcases List.mem_cons.mp j with rfl|j
      · exact k
      exact (h _ j).grow z
    rw [if_neg (fun y => n (List.contains_iff_mem.mp y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at r ⊢ <;> omega

end
end MC.Cut.Strip.Fold.Triad.Drop
