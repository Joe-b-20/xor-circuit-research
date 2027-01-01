import RankOneTight
import PayPivot
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b c f : Gate}
/-- Recompute the projected cut program after buying any missing cut inputs.
    Every exclusive equation killed in this larger pool consumes a purchase. -/
theorem boughtGeneral (p : Minimum F) {f : Mask → Mask}
    (lin : ∀ g ∈ remnant F B, f (val g) = f g.1 ^^^ f g.2)
    (fix : ∀ x, target B x → f x = x)
    (ok : containsAll (free F B) L)
    (src : ∀ x, port F B x → f x ∈ L.map val ++ free F B) :
    ((remnant F B).filter (fun g =>
      !liveImage (L.map val ++ free F B) f g)).length ≤ L.length := by
  let D := L.map val ++ free F B
  let K := (remnant F B).filter (liveImage D f)
  let R := K.map (relabel f)
  obtain ⟨run,t⟩ := (residualExact p B).1
  obtain ⟨v,m⟩ := transferImage run (f:=f) (T:=D)
    (fun g n x b a => src x ⟨b,g,n,a⟩) lin
  have h : complete F B (R ++ L) := by
    refine ⟨ready ok v,?_⟩
    intro i s b x a
    rw [List.map_append,List.append_assoc]
    rcases List.mem_append.mp (t i s b a) with l|l
    · have y := m _ l
      have u : f x = x := fix _ ⟨i,s,b,a⟩
      rw [u] at y
      exact y
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr l)))
  have z := residual p h
  have n := (newSpec (free F B) ((R ++ L).map val)).2.2
  have y := splitLength F B
  have count := (List.filter_append_perm (liveImage D f) (remnant F B)).length_eq
  rw [List.length_append] at count
  unfold alone cost at z
  rw [List.length_map,List.length_append] at n
  have e : R.length = K.length := List.length_map _
  change K.length + ((remnant F B).filter (fun g => !liveImage D f g)).length =
    (remnant F B).length at count
  change ((remnant F B).filter (fun g => !liveImage D f g)).length ≤ L.length
  omega

variable {φ : Mask → Mask}

def missingImages (F : List Gate) (B : Nat → Bool) (φ : Mask → Mask) :=
  distinctNew (free F B) (((free F B).filter (fun x => decide (port F B x))).map φ)

def imageLoss (F : List Gate) (B : Nat → Bool) (φ : Mask → Mask) :=
  (remnant F B).filter (fun g => !liveImage (missingImages F B φ ++ free F B) φ g)

theorem oneStep {J : Word} (buy : ∀ x ∈ J, ∃ u ∈ I, ∃ v ∈ I, u ^^^ v = x) :
    ∃ G : List Gate, containsAll I G ∧ G.map val = J := by
  induction J with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons x J ih =>
    obtain ⟨u,a,v,b,e⟩ := buy x List.mem_cons_self
    obtain ⟨G,w,y⟩ := ih (fun z m => buy z (List.mem_cons_of_mem _ m))
    exact ⟨(u,v)::G,⟨List.mem_append.mpr (.inr a),List.mem_append.mpr (.inr b),w⟩,
      by rw [List.map_cons,y];simp [val,e]⟩

/-- When each missing active image has a one-step implementation, the
    number of lost exclusive equations cannot exceed the number of distinct
    missing images. Neither invertibility nor global linearity is required. -/
theorem imagePrice (p : Minimum F)
    (lin : ∀ g ∈ remnant F B, φ (val g) = φ g.1 ^^^ φ g.2)
    (fix : ∀ x, target B x → φ x = x)
    (buy : ∀ x, port F B x → φ x ∉ free F B →
      ∃ u ∈ free F B, ∃ v ∈ free F B, u ^^^ v = φ x) :
    (imageLoss F B φ).length ≤ (missingImages F B φ).length := by
  have z : ∀ x ∈ missingImages F B φ, ∃ u ∈ free F B, ∃ v ∈ free F B, u ^^^ v = x := by
    intro x m
    obtain ⟨v,d⟩ := ((newSpec _ _).2.1 _).mp m
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp v
    exact buy j (of_decide_eq_true (List.mem_filter.mp k).2) d
  obtain ⟨G,r,e⟩ := oneStep z
  have on (x) (a : port F B x) : φ x ∈ G.map val ++ free F B := by
    rw [e]
    by_cases m : φ x ∈ free F B
    · exact List.mem_append.mpr (.inr m)
    exact List.mem_append.mpr (.inl (((newSpec _ _).2.1 _).mpr
      ⟨List.mem_map_of_mem (List.mem_filter.mpr ⟨a.1,decide_eq_true a⟩),m⟩))
  have b := boughtGeneral p lin fix r on
  have len : G.length = (missingImages F B φ).length := by rw [←e,List.length_map]
  rw [e,len] at b
  exact b

end Spill
#print axioms Spill.imagePrice
end
end MC.Cut.Strip.Fold.Triad.Core
