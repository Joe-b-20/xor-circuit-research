import MixedViews
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

/-- The actual cut inputs are the free wires read by an exclusive gate. -/
def port (F : List Gate) (B : Nat → Bool) (x : Mask) :=
  x ∈ free F B ∧ ∃ g ∈ remnant F B, x = g.1 ∨ x = g.2

def target (B : Nat → Bool) (x : Mask) :=
  ∃ i ∈ positions, B (block i) ∧ x ∈ primary (col i)

def liveImage (I : Word) (f : Mask → Mask) (g : Gate) :=
  decide (f g.1 ≠ 0 ∧ f g.2 ≠ 0 ∧ f (val g) ∉ I)

theorem localImage {I : Word} {f : Mask → Mask} (w : containsAll I L)
    (on : ∀ g ∈ L, ∀ x ∈ I, x = g.1 ∨ x = g.2 → f x ∈ I)
    (lin : ∀ g ∈ L, f (val g) = f g.1 ^^^ f g.2) :
    let R := (L.filter (liveImage I f)).map fun g => (f g.1, f g.2)
    containsAll I R ∧ ∀ x ∈ L.map val, f x ∈ R.map val ++ I := by
  induction L with
  | nil => exact ⟨trivial,by simp⟩
  | cons g L ih =>
    obtain ⟨a,b,t⟩ := w
    obtain ⟨u,d⟩ := ih t (fun j m => on j (List.mem_cons_of_mem _ m))
      (fun j m => lin j (List.mem_cons_of_mem _ m))
    have e : f (val g) = val (f g.1,f g.2) := lin g List.mem_cons_self
    have k (x) (h : x ∈ L.map val ++ I) (s : x = g.1 ∨ x = g.2) :
        f x ∈ ((L.filter (liveImage I f)).map fun g => (f g.1, f g.2)).map val ++ I :=
      (List.mem_append.mp h).elim (d x) (fun m => List.mem_append.mpr
        (.inr (on g List.mem_cons_self x m s)))
    have l := k _ a (.inl rfl)
    have r := k _ b (.inr rfl)
    dsimp only
    rw [List.filter_cons]
    split
    · rw [List.map_cons]
      refine ⟨⟨l,r,u⟩,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|q
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons_of_mem _ (d x q)
    rename_i skip
    refine ⟨u,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|q
    · by_cases z : f g.1 = 0
      · rw [e];simpa [val,z] using r
      by_cases y : f g.2 = 0
      · rw [e];simpa [val,y] using l
      exact List.mem_append.mpr (.inr (Classical.byContradiction (fun n =>
        skip (decide_eq_true ⟨z,y,n⟩))))
    exact d x q

/-- A relabeling only needs to respect XOR on the exclusive gates themselves. -/
theorem rigid (p : Minimum F) (B : Nat → Bool) (f : Mask → Mask)
    (on : ∀ x, port F B x → f x ∈ free F B)
    (fix : ∀ x, target B x → f x = x)
    (lin : ∀ g ∈ remnant F B, f (val g) = f g.1 ^^^ f g.2) :
    ∀ g ∈ remnant F B, f g.1 ≠ 0 ∧ f g.2 ≠ 0 ∧ f (val g) ∉ free F B := by
  let P := liveImage (free F B) f
  let R := ((remnant F B).filter P).map fun g => (f g.1,f g.2)
  obtain ⟨w,t⟩ := (residualExact p B).1
  obtain ⟨u,v⟩ := localImage w (fun g m x n a => on x ⟨n,g,m,a⟩) lin
  have h : complete F B R := by
    refine ⟨u,?_⟩
    intro i s b x a
    rcases List.mem_append.mp (t i s b a) with m|m
    · have := v x m
      rw [fix x ⟨i,s,b,a⟩] at this
      exact this
    exact List.mem_append.mpr (.inr m)
  have a := residual p h
  have n := (newSpec (free F B) (R.map val)).2.2
  have y := splitLength F B
  have d := List.length_filter_le P (remnant F B)
  unfold alone cost at a
  rw [List.length_map] at n
  have nr : R.length = ((remnant F B).filter P).length := by simp [R]
  have eq : ((remnant F B).filter P).length = (remnant F B).length := by omega
  exact fun g m => of_decide_eq_true (List.length_filter_eq_length_iff.mp eq g m)

theorem survive (p : Minimum F) (B : Nat → Bool) (f : Mask → Mask)
    (on : ∀ x, port F B x → f x ∈ free F B)
    (fix : ∀ x, target B x → f x = x)
    (lin : ∀ g ∈ remnant F B, f (val g) = f g.1 ^^^ f g.2)
    (a : port F B x) : f x ≠ 0 := by
  obtain ⟨_,g,m,v⟩ := a
  have u := rigid p B f on fix lin g m
  rcases v with rfl|rfl
  · exact u.1
  exact u.2.1
#print axioms rigid
end
end MC.Cut.Strip.Fold.Triad.Core
