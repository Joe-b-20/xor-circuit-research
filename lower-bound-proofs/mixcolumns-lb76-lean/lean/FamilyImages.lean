import ValueFamily
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Portfolio
variable {T : List Nat} {τ : Nat → Word} {U R : Schedule} {f : Nat → Mask → Mask}
def repeats (T : List Nat) (U : Schedule) := mass T U - (pool T U).length
def Legal (T : List Nat) (τ : Nat → Word) (f : Nat → Mask → Mask) :=
  ∀ i ∈ T, (∀ x y, f i (x ^^^ y) = f i x ^^^ f i y) ∧
    (∀ x ∈ base, f i x ∈ base) ∧ ∀ x ∈ τ i, f i x = x
def images (U : Schedule) (f : Nat → Mask → Mask) : Schedule :=
  fun i => ((U i).filter (liveImage base (f i))).map (fun g => (f i g.1,f i g.2))
def loss (T : List Nat) (U : Schedule) (f : Nat → Mask → Mask) :=
  ∃ i ∈ T, ∃ g ∈ U i, liveImage base (f i) g ≠ true

theorem count (T : List Nat) (U : Schedule) : (pool T U).length ≤ mass T U := by
  simpa only [List.length_map] using (newSpec base ((T.flatMap U).map val)).2.2

theorem exchange (p : Optimal T τ U) (v : Ok T τ R) (h : mass T R < mass T U) :
    (pool T U).length < (pool T R).length ∧
    mass T U - mass T R + repeats T R < repeats T U := by
  have a : (pool T U).length < (pool T R).length :=
    Nat.lt_of_not_le (fun k => (Nat.not_le_of_gt h) (p.efficient R v k))
  have := count T R
  unfold repeats
  omega

theorem projected (p : Ok T τ U) (w : Legal T τ f) : Ok T τ (images U f) := by
  intro i m
  obtain ⟨lin,on,fixed⟩ := w i m
  obtain ⟨v,b⟩ := viewRun (p i m).1 (f i) lin on
  refine ⟨v,?_⟩
  intro x a
  have l := b x ((p i m).2 a)
  rw [fixed x a] at l
  exact l

theorem volume (T : List Nat) (U : Schedule) (f : Nat → Mask → Mask) :
    mass T (images U f) ≤ mass T U ∧
      (loss T U f → mass T (images U f) < mass T U) := by
  induction T with
  | nil => simp [mass,loss]
  | cons i T ih =>
    have s := List.filter_sublist (p := liveImage base (f i)) (l := U i)
    have a : (images U f i).length ≤ (U i).length := by
      rw [images,List.length_map]
      exact s.length_le
    have hd : ∀ g ∈ U i, liveImage base (f i) g ≠ true → (images U f i).length < (U i).length := by
      intro g m n
      rw [images,List.length_map]
      apply Nat.lt_of_le_of_ne s.length_le
      intro e
      exact n (List.mem_filter.mp ((s.eq_of_length e).symm ▸ m)).2
    have b := ih.1
    have k := ih.2
    simp only [mass,List.flatMap_cons,List.length_append] at b k ⊢
    refine ⟨by omega,?_⟩
    rintro ⟨j,m,g,t,n⟩
    rcases List.mem_cons.mp m with rfl | d
    · have := hd _ t n
      omega
    have := k ⟨j,d,g,t,n⟩
    omega

theorem strict (p : Optimal T τ U) (w : Legal T τ f) (l : loss T U f) :
    (pool T U).length < (pool T (images U f)).length ∧
    mass T U - mass T (images U f) + repeats T (images U f) < repeats T U :=
  exchange p (projected p.valid w) ((volume T U f).2 l)

theorem forMinimum (p : Least F) (c : Cover T τ) :
    ∃ U, Optimal T τ U ∧ (pool T U).length = F.length := by
  obtain ⟨U,u⟩ := select c p.valid.ok
  obtain ⟨G,h,_,l,_⟩ := realize c u.valid
  exact ⟨U,u,Nat.le_antisymm (u.best _ p.valid.ok) (Nat.le_trans (p.shortest G h) l)⟩
end Portfolio
end
end MC.Cut.Strip.Fold.Triad.Core
