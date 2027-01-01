import SupplyUnits
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 6000000
set_option maxRecDepth 13000
variable {G F : List Gate} {I J : Word} {x y z : Mask}

theorem restrictRun (w : containsAll I G) (r : ready I G)
    (outputs : ∀ x ∈ primary (col 3), x ∈ I → x ∈ J)
    (basis : ∀ x ∈ I, valid x → x ∈ J)
    (ops : ∀ g ∈ G, ∀ x ∈ I, x = g.1 ∨ x = g.2 → x ∈ J) :
    containsAll J G ∧ ready J G := by
  constructor
  · suffices ∀ F : List Gate, F ⊆ G → containsAll I F → containsAll J F from
      this _ (List.Subset.refl _) w
    intro F
    induction F with
    | nil => exact fun _ _ => True.intro
    | cons g F ih =>
      intro s k
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      exact ⟨List.mem_append.mpr ((List.mem_append.mp k.1).imp_right fun m => ops g a _ m (.inl rfl)),
        List.mem_append.mpr ((List.mem_append.mp k.2.1).imp_right fun m => ops g a _ m (.inr rfl)),ih b k.2.2⟩
  have b (x) (a : x ∈ G.map val ++ I) (v : valid x) : x ∈ G.map val ++ J :=
    List.mem_append.mpr ((List.mem_append.mp a).imp_right (fun m => basis _ m v))
  obtain ⟨s,x,h,y,i,z,j,k⟩ := r
  exact ⟨fun _ m => List.mem_append.mpr ((List.mem_append.mp (s m)).imp_right (outputs _ m)),
      x,b _ h k.2.1,y,b _ i k.2.2.1,z,b _ j k.2.2.2,k⟩

theorem twoZero (p : Pure x) (e : nib 2 x ≠ 0) : point x = 0 := by
  have y := p 2 (by decide) e
  unfold localTo stripe at y
  unfold point Twelve.pack Joint.image stripe;bv_decide

/-- The restriction on position 2 can be removed completely. -/
theorem oneSide (w : containsAll I G) (r : ready I G) (p : basic I) (hi : small I 7) :
    16 ≤ G.length := by
  apply Nat.le_of_not_gt;intro n
  have cap3 := three w r p (by omega)
  let J := I.filter (fun x => nib 2 x == 0 || (taps G).contains x)
  have s : J ⊆ I := fun _ h => (List.mem_filter.mp h).1
  have pure : basic J := ⟨fun _ h => p.1 _ (s h),fun i m _ h => p.2 i m _ (s h)⟩
  have pos : ∀ x ∈ primary (col 3), nib 2 x ≠ 0 := by
    have e : (primary (col 3)).all (fun x => nib 2 x != 0) := by native_decide
    exact fun _ h => bne_iff_ne.mp (List.all_eq_true.mp e _ h)
  obtain ⟨a,b⟩ := restrictRun (J:=J) w r
    (fun x u m => ((bne_iff_ne.mp (List.all_eq_true.mp needed.2.1 _ u)) (twoZero (p.1 _ m) (pos _ u))).elim)
    (fun _ m v => List.mem_filter.mpr ⟨m,Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr v.2))⟩)
    (by
      intro g d x m e
      refine List.mem_filter.mpr ⟨m,Bool.or_eq_true_iff.mpr ?_⟩
      by_cases h : nib 2 x = 0
      · exact .inl (beq_iff_eq.mpr h)
      have t := twoZero (p.1 _ m) h
      refine .inr (List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨g,d,?_⟩))
      rcases e with rfl|rfl <;> simp [entries,t])
  obtain ⟨v,y⟩ := pureRun a b pure (by omega)
  let U := J.filter clearAt
  have sub : U ⊆ J := fun _ m => (List.mem_filter.mp m).1
  have u : basic U := ⟨fun _ m => pure.1 _ (sub m),fun i m _ h => pure.2 i m _ (sub h)⟩
  have h7 : small U 7 := limited hi (fun _ m => booked 7 (s (sub m)))
  have tight (K : Word) (d : K.length ≤ 3) : small K 2 := by
    have test : ∀ x y z : Nib, Right.narrow (flag x ||| (flag y ||| (flag z ||| 0))) := by native_decide
    match K with
    | [] => exact test 0 0 0
    | [x] => exact test (nib 2 x) 0 0
    | [x,y] => exact test (nib 2 x) (nib 2 y) 0
    | [x,y,z] => exact test (nib 2 x) (nib 2 y) (nib 2 z)
    | _::_::_::_::_ => simp at d
  have h2 : small U 2 := by
    apply limited (tight _ cap3)
    intro x m
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp (sub m)).2 with e|e
    · rw [beq_iff_eq.mp e,inside,show flag 0 = 0 by decide];simp
    exact booked _ (List.contains_iff_mem.mp e)
  have := barrier v y u h7 h2
  omega
#print axioms oneSide
end MC.Cut.Strip.Supply
