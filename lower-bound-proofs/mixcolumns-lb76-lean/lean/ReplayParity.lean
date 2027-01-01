import ReplayInternal
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical

def parity (I : Word) := I.foldr (fun x v => x ^^^ v) 0

theorem xorClear (a : Clear x) (b : Clear y) : Clear (x ^^^ y) := by
  unfold Clear at *;constructor <;> bv_decide

/-- There is only one difference to pay for, even when neither terminal
mask is in stock. The replacement offset itself may be absent. -/
theorem parityPrice (q : Exact F T r) (c : Channel F whole T i h j k)
    (l : TreeLaw F T h k) (u : ∀ z ∈ limits F T, Clear z)
    (a : x ∈ (0:Mask)::stage F) (b : Clear x)
    (p : CanBuy F (parity (limits F T) ^^^ x) t) :
    88 + Routes.absent F ≤ F.length + t := by
  obtain ⟨P,d,m⟩ := beginBuild q.valid
  obtain ⟨Q,e,_,v,w⟩ := p.use d
  have n : kept Q.root ≤ kept F + t := by unfold Bundle.totalCost at *;omega
  obtain ⟨s,z⟩ := bitOf q.nz
  have y := atMostTwo q l
  match eq : limits F T with
  | [] =>
    apply shiftBound q z a (isSafe b) e.wf e.fr e.cover _ n
    simp [Bridges,eq]
  | [r₁] =>
    apply shiftBound q z a (isSafe b) e.wf e.fr e.cover _ n
    intro o f
    rw [eq,List.mem_singleton] at f
    rw [f]
    simpa [eq,parity,top] using v
  | [r₁,r₂] =>
    have guard := guarded q c l (by simp [eq]) z
    have f := xorClear (u r₁ (by simp [eq])) b
    apply internalPrice q z guard (isSafe f) e.wf e.fr e.cover _ n
    intro o h'
    rw [eq] at h'
    rcases List.mem_cons.mp h' with y1|y'
    · rw [y1,show r₁ ^^^ (r₁ ^^^ x) = x by bv_decide]
      exact List.mem_cons.mpr ((List.mem_cons.mp a).imp_right fun h => e.cover h)
    rw [List.mem_singleton.mp y',show r₂ ^^^ (r₁ ^^^ x) = (r₁ ^^^ r₂) ^^^ x by bv_decide]
    simpa [eq,parity,top] using v
  | _::_::_::_ => simp [eq] at y

theorem parityBarrier (q : Exact F T r) (c : Channel F whole T i h j k)
    (l : TreeLaw F T h k) (u : ∀ z ∈ limits F T, Clear z) (n : F.length ≤ 87) :
    ∀ x ∈ (0:Mask)::stage F, Clear x → parity (limits F T) ^^^ x ∉ (0:Mask)::stage F := by
  intro x a b m
  have := parityPrice q c l u a b (buyFree m);omega

theorem easySplit (p : Valid F) (s : i ∈ positions) (e : i ≠ 1) (f : i ≠ 4)
    (a : x &&& stripe i = x) (n : x ≠ stripe i) :
    ∃ z ∈ (0:Mask)::stage F, Clear z ∧ CanBuy F (x ^^^ z) 1 := by
  have table : ∀ j ∈ positions, j ≠ 1 → j ≠ 4 → ∀ u : Nib, spread j u ≠ stripe j →
      options.any fun b =>
        let G := combine (atoms j (u ^^^ b))
        ((0:Mask)::inputs).contains (spread j b) && decide (Clear (spread j b)) &&
        readyList (0::inputs) G && (G.map val ++ (0::inputs)).contains (spread j u ^^^ spread j b) &&
        decide (G.length ≤ 1) := by native_decide
  have k := table _ s e f (nib i x)
  rw [spreadEq s a] at k
  obtain ⟨z,_,d⟩ := List.any_eq_true.mp (k n)
  simp only [Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at d
  obtain ⟨⟨⟨⟨h,b⟩,w⟩,m⟩,l⟩ := d
  exact ⟨_,List.mem_cons.mpr ((List.mem_cons.mp h).imp_right fun v => (stageInfo p.fr).1 v),
    b,buyOf p w m l (.inl (List.Subset.refl _))⟩

theorem clearLane (s : i ∈ positions) (e : i ≠ 1) (f : i ≠ 4)
    (a : x &&& stripe i = x) : Clear x := by
  have c : ∀ j ∈ positions, j ≠ 1 → j ≠ 4 → Clear (stripe j) := by native_decide
  have b := c _ s e f;unfold Clear at b ⊢;constructor <;> bv_decide

theorem helpSplit (p : Valid F) (s : i ∈ positions) (a : x &&& stripe i = x)
    (n : x ∉ (0:Mask)::inputs) : CanBuy F (stripe i ^^^ x) 1 := by
  have table : ∀ j ∈ positions, ∀ u : Nib, spread j u ∉ (0:Mask)::inputs →
      let G := combine (atoms j (u ^^^ 15))
      readyList (0::inputs) G ∧ (G.map val ++ (0::inputs)).contains (stripe j ^^^ spread j u) ∧
      G.length ≤ 1 := by native_decide
  have d := table _ s (nib i x)
  rw [spreadEq s a] at d
  obtain ⟨w,m,l⟩ := d n
  exact buyOf p w (List.contains_iff_mem.mp m) l (.inl (List.Subset.refl _))

theorem fullParity (q : Exact F T r) (c : Channel F whole T i h j k)
    (l : TreeLaw F T h k) (s : t ∈ positions) (e : t ≠ 1) (f : t ≠ 4)
    (a : Common t (limits F T)) (n : F.length ≤ 86 + Routes.absent F) :
    parity (limits F T) = stripe t ∧ Bare F t := by
  have u : ∀ z ∈ limits F T, Clear z := fun _ m => clearLane s e f (a _ m)
  have same (I : Word) (v : Common t I) : parity I &&& stripe t = parity I := by
    induction I with
    | nil => simp [parity]
    | cons y I ih =>
      have h₁ := v y List.mem_cons_self
      have h₂ := ih (fun _ m => v _ (List.mem_cons_of_mem _ m))
      change (y ^^^ parity I) &&& stripe t = y ^^^ parity I
      bv_decide
  have eq : parity (limits F T) = stripe t := by
    apply Classical.byContradiction;intro o
    obtain ⟨z,b,y,w⟩ := easySplit q.valid s e f (same _ a) o
    have := parityPrice q c l u b y w;omega
  refine ⟨eq,?_⟩
  intro x m d
  apply Classical.byContradiction;intro o
  have w := helpSplit q.valid s d o
  rw [←eq] at w
  have := parityPrice q c l u (List.mem_cons_of_mem _ m) (clearLane s e f d) w
  omega

end
end MC.Cut.Strip.Replay
