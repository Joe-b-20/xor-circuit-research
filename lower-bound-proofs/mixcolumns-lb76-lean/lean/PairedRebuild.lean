import MergeViews
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Parallel
open MC.Innovations (sums)
open Spill
variable {M N : Mask} {I : Word}
def offers (F : List Gate) (B : Nat → Bool) (M N : Mask) (i : Nat) :=
  if B i then mapped F M i else mapped F N i

theorem includedLeft (a : B i) : mapped F M i ⊆ leftRun F B M := by
  intro j m
  obtain ⟨g,v,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,b⟩ := List.mem_filter.mp v
  obtain ⟨k,d⟩ := List.mem_filter.mp u
  obtain ⟨n,h,l,y,z⟩ := of_decide_eq_true d
  have r : onSide F B g := decide_eq_true ⟨n,h,l,by rw [beq_iff_eq.mp y];exact a,z⟩
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨k,Bool.and_eq_true_iff.mpr ⟨r,b⟩⟩)

theorem programs (p : Valid F) (w : Window B M) (z : Window (complement B) N) :
    Offers F whole (offers F B M N) := by
  intro i m _
  unfold offers
  split
  next h => exact (mappedIn p w).1 _ m h
  next h => exact (mappedIn p z).1 _ m (by simp [complement,h])

theorem includesPair (F : List Gate) (B : Nat → Bool) (M N : Mask) (i : Nat) :
    offers F B M N i ⊆ merged F B M N byPair := by
  intro j m
  unfold offers at m
  split at m
  next h => exact List.mem_append.mpr (.inr (includedLeft h m))
  next h =>
    have u := includedLeft (B:=complement B) (by simp [complement,h] : complement B i) m
    obtain ⟨g,v,rfl⟩ := List.mem_map.mp u
    obtain ⟨a,b⟩ := List.mem_filter.mp v
    by_cases s : active F B M g ∧ shift M g = shift N g
    · rw [←s.2]
      exact List.mem_append.mpr (.inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨a,s.1⟩)))
    exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨a,by simp [chargeRight,b,byPair];grind⟩)))

theorem coverage (p : Valid F) (w : Window B M) (z : Window (complement B) N)
    {φ : Gate → Gate → Bool} (safeφ : safe φ) :
    complete F whole (merged F B M N φ) := by
  obtain ⟨ok,sub⟩ := mergeRun p w z safeφ
  refine ⟨ok,?_⟩
  intro i u k x m
  have b := (outsideOK p whole).2.1
  have h := (programs p w z _ (blockMem u) k).2 _ u rfl m
  unfold offers at h
  split at h
  next y =>
    rcases List.mem_append.mp h with r|t
    · exact List.mem_append.mpr (.inl (List.map_subset val
        (fun _ d => List.mem_append.mpr (.inr (includedLeft y d))) r))
    exact List.mem_append.mpr (.inr (b t))
  next y =>
    apply sub
    have q : complement B (block i) := by simp [complement,y]
    exact List.mem_append.mpr ((List.mem_append.mp h).imp
      (fun v => List.map_subset val (includedLeft q) v) (fun v => b v))

/-- Count lost physical gates once, even if both selected programs omit them.
    An extra computation is needed only when two live images *differ*. -/
theorem reconstruct (p : Valid F) (w : Window B M) (z : Window (complement B) N) :
    ∃ G, Computes G ∧ Fresh G ∧ G.length + D F B M N ≤ F.length + V F B M N := by
  obtain ⟨ok,c⟩ := coverage p w z safeValue
  have run := Core.ready (outsideOK p whole).1 ok
  have goals : outputs ⊆ (merged F B M N byValue ++ outside F whole).map val ++ (0::inputs) := by
    rw [List.map_append,List.append_assoc]
    intro x m
    obtain ⟨i,q,d⟩ := List.mem_flatMap.mp (outputCover m)
    exact c _ q rfl d
  obtain ⟨G,h,t,l,_⟩ := assemble run goals
  have k := account F B M N byValue
  have a : (outside F whole).length ≤ F.length := List.length_filter_le _ _
  rw [List.length_append] at l
  unfold alone at k
  unfold V
  exact ⟨G,h,t,by omega⟩

def leaks (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  ∃ x, reaches F B x ∧ x ∉ stage F ∧ x &&& M ≠ x

theorem less (p : Valid F) (t : leaks F B M ∨ leaks F (complement B) N)
    (w : Window B M) (z : Window (complement B) N) :
    bill whole (offers F B M N) < bill whole (cone F) := by
  have drop {C : Nat → Bool} {U : Mask} (q : leaks F C U) (a : Window C U) :
      ∃ i ∈ blocks, C i ∧ (mapped F U i).length < (cone F i).length := by
    obtain ⟨x,r,n,d⟩ := q
    obtain ⟨g,m,h,f⟩ := loses p a r n d
    obtain ⟨e,i,j,k,y⟩ := of_decide_eq_true h
    refine ⟨_,blockMem j,k,?_⟩
    rw [mapped,List.length_map]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨g,List.mem_filter.mpr ⟨m,decide_eq_true ⟨e,i,j,by simp,y⟩⟩,f⟩
  have someDrop : ∃ i ∈ blocks, (offers F B M N i).length < (cone F i).length := by
    rcases t with a|a
    · obtain ⟨i,j,k,y⟩ := drop a w
      exact ⟨i,j,by simpa [offers,k] using y⟩
    obtain ⟨i,j,k,y⟩ := drop a z
    have b : ¬B i := by simpa [complement] using k
    exact ⟨i,j,by simpa [offers,b] using y⟩
  obtain ⟨i,j,k⟩ := someDrop
  unfold bill
  suffices ∀ L : List Nat, (L.map fun i => (offers F B M N i).length).sum +
      (if i ∈ L then 1 else 0) ≤ (L.map fun i => (cone F i).length).sum from by
    have b := this (blocks.filter whole)
    rw [if_pos (List.mem_filter.mpr ⟨j,rfl⟩)] at b
    exact b
  intro L;induction L with
  | nil => simp
  | cons t L ih =>
    have u : (offers F B M N t).length ≤ (cone F t).length := by
      unfold offers;split <;> rw [mapped,List.length_map] <;> exact List.length_filter_le _ _
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases e : i = t
    · subst t;rw [if_pos (.inl rfl)];omega
    simp only [e,false_or];omega

theorem strict (p : Least F) (w : Window B M) (z : Window (complement B) N)
    (t : leaks F B M ∨ leaks F (complement B) N) : D F B M N < changed F B M N := by
  apply Nat.lt_of_not_ge;intro v
  have k := account F B M N byPair
  unfold changed at v
  have h : (merged F B M N byPair).length ≤ alone F whole := by omega
  have a := familyExchange p (programs p.valid w z) (mergeRun p.valid w z safePair).1
    (fun i _ _ _ g => List.mem_append.mpr (.inl (includesPair F B M N i g))) h
  exact Nat.not_lt_of_ge a (less p.valid t w z)
end Parallel
end
end MC.Cut.Strip.Fold.Triad.Core
