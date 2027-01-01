import TrailObserve
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask} {H : List Gate}

structure Prepared (F : List Gate) (T : Mask) (H : List Gate) : Prop where
  pool : Pool F seeAt H
  full : ∀ g ∈ F, Reach F seeAt (val g ^^^ T) → val g ^^^ T ∈ stage H

theorem prepare (p : Valid F) (T : Mask) : ∃ H, Prepared F T H := by
  have all (G : List Gate) : ∃ H, Pool F seeAt H ∧
      ∀ g ∈ G, Reach F seeAt (val g ^^^ T) → val g ^^^ T ∈ stage H := by
    induction G with
    | nil =>
      obtain ⟨H,y⟩ := startPool p seeAt
      exact ⟨H,y,by simp⟩
    | cons h G ih =>
      obtain ⟨H,y,w⟩ := ih
      by_cases a : Reach F seeAt (val h ^^^ T)
      · obtain ⟨L,m,k,r⟩ := install a y
        refine ⟨L,m,?_⟩
        intro g z b
        rcases List.mem_cons.mp z with rfl|l
        · exact r
        exact k (w _ l b)
      refine ⟨H,y,?_⟩
      intro g z b
      rcases List.mem_cons.mp z with rfl|l
      · contradiction
      exact w _ l b
  obtain ⟨H,y,w⟩ := all F
  exact ⟨H,y,w⟩

theorem prepaid (q : Exact F T r) (v : Oriented F T g i j)
    (b : Prepared F T H) (l : place F (val g) t = j) :
    val g ^^^ T ∈ Bundle.supply (model F H) t := by
  have p := q.valid
  have y := b.pool
  have u := v.2.2.1;have z := v.2.2.2.1
  have s := (List.mem_filter.mp u).1
  have tt := (List.mem_filter.mp z).1
  have eq : val g ^^^ T = seeAt i (val g) := by rw [←v.2.2.2.2.2.1,Flow.rest];bv_decide
  by_cases e : block i = block j
  · rcases sameBlock s tt v.2.2.2.2.1 e with ⟨d,rfl⟩|⟨d,rfl⟩
    · have k : t = j := by
        rw [place] at l;split at l
        next c => exact ((prevPlain c.1).1 (l.symm ▸ d)).elim
        exact l
      subst t;rw [eq]
      have a : j=1 ∨ j=4 := by simpa [dropHigh] using d
      have n : seeAt (j-1) (val g) ≠ 0 := projNZ q v
      have f : Lens.window (j-1) &&& stripe j = 0 := by rcases a with rfl|rfl <;> decide
      have b : seeAt (j-1) (val g) &&& stripe j = 0 := by unfold seeAt;bv_decide
      have m := modelStock p y s v.1 u
      rw [Bundle.stock,Bundle.plain _ (prevPlain d).1] at m
      apply List.mem_cons_of_mem;apply List.mem_append_right
      rw [Bundle.carry,if_pos d]
      exact List.mem_filter.mpr ⟨List.mem_append.mpr ((List.mem_append.mp m).imp_right
        (fun x => (List.mem_cons.mp x).resolve_left n)),beq_iff_eq.mpr b⟩
    have a := (q.inside d v.1 z u).2.2
    exact (q.nz (by rw [←v.2.2.2.2.2.1,Flow.rest,a];simp)).elim
  obtain ⟨t0,w⟩ := bitOf q.nz
  have reg : block i = r := regionMark q (v.outside w)
  have c := q.clean tt (fun h => e (reg.trans h.symm))
  have a := crossReach p s tt e c (tailVal (List.mem_map_of_mem v.1)) (used u) (used z) (projNZ q v)
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (b.full _ v.1 (eq.symm ▸ a)))

theorem fullValue (q : Exact F T r) (m : g ∈ F) (e : 1 < weightAt F g)
    (s : j ∈ positions) (u : usedAt F j (val g)) (v : seeAt j T = T) :
    seeAt j (val g) = val g := by
  have a := q.narrow _ s trivial _ (tailVal (List.mem_map_of_mem m)) u (Lens.offStage e)
  have b := q.nz
  unfold EitherZero Flow.rest at a;unfold seeAt at a v ⊢;bv_decide

theorem available (q : Exact F T r) (p : Prepared F T H) (m : g ∈ F)
    (e : 1 < weightAt F g) (s : j ∈ positions) (u : usedAt F j (val g)) (v : seeAt j T = T) :
    val g ^^^ T ∈ Bundle.supply (model F H) j := by
  obtain ⟨i,k,a⟩ := orient q m e
  have w := charged s u (Lens.offStage e)
  have b := (placedView _ (Lens.offStage e) j).trans (fullValue q m e s u v)
  have eq : seeAt (place F (val g) j) T = T := by
    have h := q.contains m e
    unfold seeAt at b ⊢;bv_decide
  exact prepaid q a p (cleanOnly q a w eq)

end
end MC.Cut.Strip.Trail
