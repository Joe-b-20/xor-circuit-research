import ConeLaw
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
def basket (B : Nat → Bool) (L : Nat → List Gate) := (blocks.filter B).flatMap L
def bill (B : Nat → Bool) (L : Nat → List Gate) := ((blocks.filter B).map fun r => (L r).length).sum
def joined (F : List Gate) (B : Nat → Bool) (L : Nat → List Gate) :=
  basket B L ++ outside F B

variable {D : Nat → List Gate}

theorem basketLength (B : Nat → Bool) (D : Nat → List Gate) : (basket B D).length = bill B D := by
  unfold basket bill
  generalize blocks.filter B = C
  induction C with
  | nil => rfl
  | cons i C ih => rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]

theorem offerMember (m : r ∈ blocks) (a : B r) : D r ⊆ basket B D :=
  fun _ b => List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨m,a⟩,b⟩

def Offers (F : List Gate) (B : Nat → Bool) (D : Nat → List Gate) :=
  ∀ r ∈ blocks, B r → Offer F r (D r)

theorem basketOK (w : Offers F B D) :
    containsAll (0 :: stage F) (basket B D) := by
  suffices ∀ C : List Nat, C ⊆ blocks.filter B → containsAll (0::stage F) (C.flatMap D)
    from this _ (List.Subset.refl _)
  intro C
  induction C with
  | nil => exact fun _ => trivial
  | cons r C ih =>
    intro s
    obtain ⟨a,b⟩ := List.cons_subset.mp s
    obtain ⟨m,d⟩ := List.mem_filter.mp a
    rw [List.flatMap_cons]
    exact ready (ih b) (Bundle.monoRun (w r m d).1 (fun _ h => List.mem_append.mpr (.inr h)))

theorem outputCover : outputs ⊆ positions.flatMap (fun i => primary (col i)) := by native_decide

theorem joinOK (p : Valid F) (w : Offers F B D) :
    containsAll (0 :: inputs) (joined F B D) ∧
    outputs ⊆ (joined F B D).map val ++ (0 :: inputs) := by
  obtain ⟨a,b,c⟩ := outsideOK p B
  refine ⟨ready a (Bundle.monoRun (basketOK w) b),?_⟩
  intro x m
  obtain ⟨i,u,h⟩ := List.mem_flatMap.mp (outputCover m)
  rw [joined,List.map_append,List.append_assoc]
  by_cases z : B (block i)
  · have v := blockMem u
    exact List.mem_append.mpr ((List.mem_append.mp ((w _ v z).2 i u rfl h)).imp
      (fun x => List.map_subset val (offerMember v z) x) (fun x => b x))
  exact List.mem_append.mpr (.inr (c _ u z h))

theorem joinTight (p : Least F) (w : Offers F B D) (h : bill B D ≤ alone F B) :
    Valid (joined F B D) ∧ (joined F B D).length = F.length ∧
    stage F ⊆ stage (joined F B D) := by
  obtain ⟨a,b⟩ := joinOK p.valid w
  obtain ⟨T,c,t,d,s⟩ := assembleSub a b
  have n := p.shortest T c
  have u : (outside F B).length ≤ F.length := List.length_filter_le _ _
  have f : (joined F B D).length ≤ F.length := by
    rw [joined,List.length_append,basketLength]
    unfold alone at h;omega
  have e := s.eq_of_length (by omega)
  subst T
  refine ⟨⟨c,t⟩,by omega,stageMono p.valid ⟨c,t⟩ ?_⟩
  intro g m y
  exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨m,decide_eq_true (.inl y)⟩))

theorem volumeBound (p : Valid F) (w : Offers F B D) (v : Valid (joined F B D))
    (inc : stage F ⊆ stage (joined F B D)) :
    volume (joined F B D) + bill B (cone F) ≤ volume F + bill B D := by
  unfold volume bill
  suffices ∀ A : List Nat, A ⊆ blocks →
      (A.map fun i => (cone (joined F B D) i).length).sum +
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
    · have u : D i ⊆ joined F B D := fun _ z => List.mem_append.mpr (.inl (offerMember m a z))
      have := cheapCone v u inc (w i m a)
      simp only [List.filter_cons,if_pos a,List.map_cons,List.sum_cons];omega
    have u : cone F i ⊆ joined F B D := fun _ z => List.mem_append.mpr (.inr (keptCone a z))
    have := cheapCone v u inc (coneOK p i)
    simp only [List.filter_cons,if_neg a,List.map_cons,List.sum_cons];omega

/-- Every family of independent replacements either costs more than the gates
    it would displace or already pays for every old ancestry separately. -/
theorem exchange (p : Least F) (w : Offers F B D) :
    alone F B ≤ bill B D ∧ (bill B D ≤ alone F B → bill B (cone F) ≤ bill B D) := by
  by_cases h : bill B D ≤ alone F B
  · obtain ⟨v,a,b⟩ := joinTight p w h
    have := p.narrow _ v a
    have := volumeBound p.valid w v b
    rw [joined,List.length_append,basketLength] at a
    unfold alone;exact ⟨by omega,fun _ => by omega⟩
  exact ⟨by omega,fun y => False.elim (h y)⟩

#print axioms exchange
end
end MC.Cut.Strip.Fold.Triad.Core
