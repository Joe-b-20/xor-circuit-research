import StrikeSpan
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Strike
open MC.Innovations (sums)
variable {V : Mask → Prop} {f : Mask → Mask} {D W I : Word}
open Spill
variable {a b c : Gate} {M : Mask}

theorem firstBasis (n : ext M a ≠ 0) (G : List Gate) : ∃ K : List Gate,
    a ∈ K ∧ K ⊆ a :: G ∧ K.Nodup ∧
    (sums (K.map (ext M))).Nodup ∧ G.map (ext M) ⊆ sums (K.map (ext M)) := by
  induction G with
  | nil => exact ⟨[a],by simp,by simp,by simp,by simp [sums];exact Ne.symm n,by simp⟩
  | cons g G ih =>
    obtain ⟨K,ma,s,nd,b,t⟩ := ih
    have sub : K ⊆ a::g::G := by
      intro h j
      rcases List.mem_cons.mp (s j) with rfl|l
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ l)
    by_cases u : ext M g ∈ sums (K.map (ext M))
    · refine ⟨K,ma,sub,nd,b,?_⟩
      rw [List.map_cons]
      exact List.cons_subset.mpr ⟨u,t⟩
    have ne : g ∉ K := fun m => u (MC.Reverse.memberSum (List.mem_map_of_mem m))
    refine ⟨g::K,List.mem_cons_of_mem _ ma,List.cons_subset.mpr
      ⟨List.mem_cons_of_mem _ List.mem_cons_self,sub⟩,List.nodup_cons.mpr ⟨ne,nd⟩,?_,?_⟩
    · rw [List.map_cons,sums]
      refine List.pairwise_append.mpr ⟨b,List.pairwise_map.mpr ?_,?_⟩
      · apply List.Pairwise.imp _ b
        intro x y ne e;apply ne;bv_decide
      intro x h y m e
      obtain ⟨z,r,rfl⟩ := List.mem_map.mp m
      apply u;rw [show ext M g = x ^^^ z by bv_decide];exact Innovations.add h r
    intro x m
    rw [List.map_cons] at m
    rw [List.map_cons]
    rcases List.mem_cons.mp m with rfl|m
    · exact MC.Reverse.memberSum List.mem_cons_self
    exact List.mem_append.mpr (.inl (t m))

theorem budget (u : a ∈ carriers F B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    ∃ K : List Gate, a ∈ K ∧ (sums (K.map (ext M))).Nodup ∧
      (Spill.surplus F B M K).length + I.length ≤ (carriers F B M).length := by
  obtain ⟨K,m,v,d,b,t⟩ := firstBasis (mx u).2.2.2 (carriers F B M)
  have r := subLen nd (Innovations.included (s.trans (Innovations.included t)))
  rw [Innovations.sumsize,Innovations.sumsize,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2),List.length_map] at r
  refine ⟨K,m,b,?_⟩
  let D := fun g : Gate => decide (g ∉ K)
  have w := (List.filter_append_perm D (carriers F B M)).length_eq
  rw [List.length_append] at w
  have j : K.length ≤ ((carriers F B M).filter fun g => !D g).length := by
    apply subLen d
    intro g k
    have h : g ∈ carriers F B M := (
      (List.mem_cons.mp (v k)).elim (fun e => e.symm ▸ u) id)
    exact List.mem_filter.mpr ⟨h,by simp [D,k]⟩
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans r j) _) (Nat.le_of_eq w)

theorem freeEq (p : Valid F) (u : g ∈ F) (c : across F whole B g)
    (m : x ∈ eqn g) : x ∈ free F B := by
  by_cases t : x ∈ stage F
  · exact (outsideOK p B).2.1 (List.mem_cons_of_mem _ t)
  by_cases l : x = val g
  · rw [l];exact freePeer u c
  have b : x = g.1 ∨ x = g.2 := by simpa [eqn,l] using m
  obtain ⟨j,n,rfl,z,_⟩ := acrossParent p u c b t
  exact freePeer n z

def touching (F : List Gate) (B : Nat → Bool) (M : Mask) (a : Gate) :=
  (altered F B M).filter (fun g => decide (val a ∈ eqn g))

def paired (F : List Gate) (B : Nat → Bool) (a : Gate) (k : Gate) :=
  decide (val k ^^^ val a ∈ free F B)

private theorem countBy {α : Type} [DecidableEq α] (T : List α) (R : Gate → α → Prop)
    (nd : G.Nodup) (all : ∀ g ∈ G, ∃ a ∈ T, R g a)
    (one : ∀ g ∈ G, ∀ h ∈ G, ∀ a ∈ T, R g a → R h a → g = h) :
    G.length ≤ T.length := by
  induction G generalizing T with
  | nil => simp
  | cons g G ih =>
    obtain ⟨a,x,d⟩ := all _ List.mem_cons_self
    have rem : T.erase a ⊆ T := List.erase_subset
    obtain ⟨n,m⟩ := List.nodup_cons.mp nd
    have q : G.length ≤ (T.erase a).length := by
      apply ih _ m
      · intro h u
        obtain ⟨b,y,j⟩ := all _ (List.mem_cons_of_mem _ u)
        have ne : b ≠ a := by
          intro e
          subst b
          exact n ((one _ (List.mem_cons_of_mem _ u) _ List.mem_cons_self a x j d) ▸ u)
        exact ⟨b,(List.mem_erase_of_ne ne).mpr y,j⟩
      intro i l j y b k
      exact one _ (List.mem_cons_of_mem _ l) _ (List.mem_cons_of_mem _ y) b (rem k)
    rw [List.length_erase_of_mem x] at q
    have := List.length_pos_of_mem x
    rw [List.length_cons];omega

theorem incidence (p : Valid F) (w : Window B M) (u : a ∈ carriers F B M)
    (m : a ∈ H) (b : (sums (H.map (ext M))).Nodup) :
    (touching F B M a).length ≤ ((Spill.surplus F B M H).filter (paired F B a)).length := by
  have z (g) (k : g ∈ touching F B M a) : Pays F B M g ∧ val a ∈ eqn g := by
    obtain ⟨v,s⟩ := List.mem_filter.mp k
    obtain ⟨r,t,e,n⟩ := members v
    exact ⟨⟨r,t,e,n⟩,of_decide_eq_true s⟩
  have d (k) (j : k ∈ Spill.surplus F B M H) : k ∈ F ∧ k ≠ a :=
    ⟨(mx (List.mem_filter.mp j).1).1,fun e => (show k ∉ H from of_decide_eq_true (List.mem_filter.mp j).2) (e ▸ m)⟩
  apply countBy _ (fun g k => val k ∈ eqn g) ((((gatesND p.fr).filter _).filter _).filter _)
  · intro g v
    obtain ⟨q,r⟩ := z _ v
    obtain ⟨k,h,l⟩ := q.hasSurplus p w b
    have n : val k ≠ val a := fun e => (d k h).2 (sameGate p.fr (mx u).1 (d k h).1 e)
    have s : val k ^^^ val a ∈ eqn g := by
      simp only [eqn,val,List.mem_cons,List.not_mem_nil,or_false] at l r n ⊢
      bv_decide
    exact ⟨k,List.mem_filter.mpr ⟨h,decide_eq_true (freeEq p q.mem q.acrossCut s)⟩,l⟩
  intro g v h t k j e f
  obtain ⟨r,n⟩ := d k (List.mem_filter.mp j).1
  exact pairUnique p (z _ v).1.mem (z _ t).1.mem r (mx u).1
    (decide_eq_true ⟨n,e,(z _ v).2⟩) (decide_eq_true ⟨n,f,(z _ t).2⟩)
end Strike
end
end MC.Cut.Strip.Fold.Triad.Core
