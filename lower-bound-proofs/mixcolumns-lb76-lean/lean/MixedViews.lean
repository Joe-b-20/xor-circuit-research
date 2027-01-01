import DenseCuts
import ConeView
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
abbrev Views := Nat → Mask → Mask

/-- All choices are simultaneous. Different blocks may make different
    changes to their intermediate values. -/
structure LegalViews (F : List Gate) (B : Nat → Bool) (f : Views) : Prop where
  linear : ∀ r ∈ blocks, B r → ∀ x y, f r (x ^^^ y) = f r x ^^^ f r y
  base : ∀ r ∈ blocks, B r → ∀ x ∈ stage F, f r x ∈ (0 :: stage F)
  targets : ∀ i ∈ positions, B (block i) → ∀ x ∈ primary (col i), f (block i) x = x

def viewed (F : List Gate) (f : Views) (r : Nat) :=
  ((cone F r).filter (fun g => decide (f r g.1 ≠ 0 ∧ f r g.2 ≠ 0 ∧
    f r (val g) ∉ (0::stage F)))).map (fun g => (f r g.1, f r g.2))

theorem legalPrograms {f : Views} (p : Valid F) (b : LegalViews F B f) :
    Offers F B (viewed F f) := by
  intro r m s
  apply viewOffer p m (f r) (b.linear r m s) (b.base r m s)
  intro i a e
  subst r;exact b.targets i a s

theorem linearCut (p : Minimum F) (B : Nat → Bool) (f : Views) (b : LegalViews F B f) :
    alone F B ≤ cost F B (basket B (viewed F f)) :=
  reusable p (legalPrograms (MinimumValid p) b)

theorem masksCut (p : Minimum F) (B : Nat → Bool) (M : Nat → Mask)
    (full : ∀ r ∈ blocks, B r → ∀ i ∈ positions,
       stripe i &&& M r = 0 ∨ stripe i &&& M r = stripe i)
    (fix : ∀ i ∈ positions, B (block i) → ∀ x ∈ primary (col i), x &&& M (block i) = x) :
    alone F B ≤ cost F B (basket B (viewed F (fun r x => x &&& M r))) := by
  apply linearCut p
  exact ⟨fun _ _ _ _ _ => by bv_decide,fun r m s => maskStage (MinimumValid p) _ (full r m s),fix⟩

/-- An explicit certificate of a physical improvement on a candidate of
    any size. The unchanged gates are counted only once. -/
theorem shorten (p : Valid F) {D : Nat → List Gate} (w : Offers F B D)
    (h : cost F B (basket B D) < alone F B) :
    ∃ G, Computes G ∧ Fresh G ∧ G.length + alone F B ≤ F.length + cost F B (basket B D) ∧
      G.length < F.length := by
  obtain ⟨a,t,b⟩ := outsideOK p B
  let L := basket B D
  let K := compress (free F B) L
  have u : containsAll (free F B) L := Bundle.monoRun (basketOK w) t
  have h1 : containsAll (0::inputs) (K ++ outside F B) := ready a (compressOK u)
  have h2 : outputs ⊆ (K ++ outside F B).map val ++ (0::inputs) := by
    intro x m
    obtain ⟨i,y,v⟩ := List.mem_flatMap.mp (outputCover m)
    rw [List.map_append,List.append_assoc]
    by_cases z : B (block i)
    · apply keptValues (free F B) L
      have o := blockMem y
      exact List.mem_append.mpr ((List.mem_append.mp ((w _ o z).2 _ y rfl v)).imp
        (fun x => List.map_subset val (offerMember o z) x) (fun x => t x))
    exact List.mem_append.mpr (.inr (b _ y z v))
  obtain ⟨G,c,f,d,_⟩ := assemble h1 h2
  have e : K.length = cost F B (basket B D) := by rw [cost,←compressMap,List.length_map]
  rw [List.length_append,e] at d
  unfold alone at h ⊢
  exact ⟨G,c,f,by omega,by omega⟩

def freshCopies (F : List Gate) (B : Nat → Bool) (f : Views) (g : Gate) :=
  distinctNew (free F B) (((blocks.filter B).filter (fun r => sees F r g &&
    decide (f r g.1 ≠ 0 ∧ f r g.2 ≠ 0 ∧ f r (val g) ∉ 0 :: stage F))).map
    (fun r => f r (val g)))

/-- Collisions between different old gates count only once. -/
theorem copyUnion (p : Minimum F) (B : Nat → Bool) (f : Views) (b : LegalViews F B f) :
    alone F B ≤ (distinctNew [] (F.flatMap (freshCopies F B f))).length := by
  apply Nat.le_trans (linearCut p B f b)
  apply subLen (newSpec _ _).1
  intro x m
  obtain ⟨u,n⟩ := (newSpec _ _).2.1 x |>.mp m
  obtain ⟨j,a,rfl⟩ := List.mem_map.mp u
  obtain ⟨r,v,y⟩ := List.mem_flatMap.mp a
  obtain ⟨z,o⟩ := List.mem_filter.mp v
  obtain ⟨g,w,rfl⟩ := List.mem_map.mp y
  obtain ⟨g1,g2⟩ := List.mem_filter.mp w
  obtain ⟨k,s⟩ := List.mem_filter.mp g1
  refine ((newSpec _ _).2.1 _).mpr ⟨List.mem_flatMap.mpr ⟨g,k,?_⟩,by simp⟩
  apply ((newSpec _ _).2.1 _).mpr
  refine ⟨List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨v,Bool.and_eq_true_iff.mpr ⟨s,g2⟩⟩,?_⟩,n⟩
  exact b.linear r z o _ _

#print axioms linearCut
#print axioms shorten
#print axioms copyUnion
end
end MC.Cut.Strip.Fold.Triad.Core
