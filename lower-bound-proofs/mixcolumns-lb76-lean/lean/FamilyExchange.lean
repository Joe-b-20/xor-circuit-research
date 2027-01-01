import OneGain
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
theorem familyVolume {D : Nat → List Gate} (p : Valid F) (w : Offers F B D) (sub : ∀ i ∈ blocks, B i → D i ⊆ L ++ outside F B) (v : Valid (L ++ outside F B))
    (inc : stage F ⊆ stage (L ++ outside F B)) :
    volume (L ++ outside F B) + bill B (cone F) ≤ volume F + bill B D := by
  unfold volume bill
  suffices ∀ A : List Nat, A ⊆ blocks →
      (A.map fun i => (cone (L ++ outside F B) i).length).sum +
        ((A.filter B).map fun i => (cone F i).length).sum ≤
      (A.map fun i => (cone F i).length).sum + ((A.filter B).map fun i => (D i).length).sum
    from this _ (List.Subset.refl _)
  intro A
  induction A with
  | nil => simp
  | cons i A ih =>
    intro s
    obtain ⟨m,t⟩ := List.cons_subset.mp s
    have b := ih t
    by_cases a : B i
    · have u : D i ⊆ L ++ outside F B := sub i m a
      have := cheapCone v u inc (w i m a)
      simp only [List.filter_cons,if_pos a,List.map_cons,List.sum_cons];omega
    have u : cone F i ⊆ L ++ outside F B := fun _ z => List.mem_append.mpr (.inr (keptCone a z))
    have := cheapCone v u inc (coneOK p i)
    simp only [List.filter_cons,if_neg a,List.map_cons,List.sum_cons];omega

/-- A single replacement list can serve any number of blocks at once.
    The unchanged gates may occur in each block's proof of availability. -/
theorem familyExchange (p : Least F) {D : Nat → List Gate} (w : Offers F B D)
    (u : containsAll (free F B) L) (sub : ∀ i ∈ blocks, B i → D i ⊆ L ++ outside F B)
    (e : L.length ≤ alone F B) : bill B (cone F) ≤ bill B D := by
  obtain ⟨a,b,c⟩ := outsideOK p.valid B
  have run := ready a u
  have goals : outputs ⊆ (L ++ outside F B).map val ++ (0::inputs) := by
    intro x m
    obtain ⟨i,r,t⟩ := List.mem_flatMap.mp (outputCover m)
    have other : (outside F B).map val ++ (0::inputs) ⊆ (L ++ outside F B).map val ++ (0::inputs) := by
      rw [List.map_append,List.append_assoc]
      exact fun _ h => List.mem_append.mpr (.inr h)
    by_cases z : B (block i)
    · rcases List.mem_append.mp ((w _ (blockMem r) z).2 _ r rfl t) with d|d
      · exact List.mem_append.mpr (.inl (List.map_subset val (sub _ (blockMem r) z) d))
      exact other (b d)
    exact other (c _ r z t)
  obtain ⟨T,k,fr,len,s⟩ := assembleSub run goals
  have n := p.shortest T k
  have o : (outside F B).length ≤ F.length := List.length_filter_le _ _
  have h : (L ++ outside F B).length ≤ F.length := by
    rw [List.length_append]; unfold alone at e;omega
  have eq := s.eq_of_length (by omega)
  subst T
  have v : Valid (L ++ outside F B) := ⟨k,fr⟩
  have st : stage F ⊆ stage (L ++ outside F B) := by
    apply stageMono p.valid v
    intro g m y
    exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨m,decide_eq_true (.inl y)⟩))
  have := p.narrow _ v (by omega)
  have := familyVolume p.valid w sub v st
  omega
#print axioms familyExchange
end
end MC.Cut.Strip.Fold.Triad.Core
