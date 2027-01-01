import PairPricing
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
variable {M : Mask} {a b : Gate}

theorem basisOf (M : Mask) (G : List Gate) : ∃ L : List Gate, L.Sublist G ∧
    (sums (L.map (ext M))).Nodup ∧ G.map (ext M) ⊆ sums (L.map (ext M)) := by
  induction G with
  | nil => exact ⟨[],.slnil,by simp [sums], by simp⟩
  | cons g G ih =>
    obtain ⟨L,m,n,s⟩ := ih
    by_cases i : ext M g ∈ sums (L.map (ext M))
    · refine ⟨L,m.cons g,n,?_⟩
      intro x t
      rcases List.mem_cons.mp (List.map_cons ▸ t) with rfl|t
      · exact i
      exact s t
    refine ⟨g::L,m.cons₂ g,?_,?_⟩
    · rw [List.map_cons,sums]
      refine List.pairwise_append.mpr ⟨n,List.pairwise_map.mpr ?_,?_⟩
      · apply List.Pairwise.imp _ n
        intro x y ne e;apply ne;bv_decide
      intro x t y u e
      obtain ⟨z,r,rfl⟩ := List.mem_map.mp u
      apply i;rw [show ext M g = x ^^^ z by bv_decide];exact Innovations.add t r
    intro x t
    rw [List.map_cons] at t
    rw [List.map_cons]
    rcases List.mem_cons.mp t with rfl|t
    · exact MC.Reverse.memberSum List.mem_cons_self
    exact List.mem_append.mpr (.inl (s t))

theorem exteriorBasis (p : Valid F) {I : Word} (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    ∃ L : List Gate, (sums (L.map (ext M))).Nodup ∧
      (surplus F B M L).length + I.length ≤ (carriers F B M).length := by
  obtain ⟨L,m,n,t⟩ := basisOf M (carriers F B M)
  have r := subLen nd (Innovations.included (s.trans (Innovations.included t)))
  rw [Innovations.sumsize,Innovations.sumsize,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2),List.length_map] at r
  refine ⟨L,n,?_⟩
  have dn : (carriers F B M).Nodup := (gatesND p.fr).filter _
  let D := fun g : Gate => decide (g ∉ L)
  have u := (List.filter_append_perm D (carriers F B M)).length_eq
  rw [List.length_append] at u
  have b : L.length ≤ ((carriers F B M).filter fun g => !D g).length := by
    apply subLen (m.nodup dn)
    intro g j
    exact List.mem_filter.mpr ⟨m.subset j,by simp [D,j]⟩
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans r b) _) (Nat.le_of_eq u)

theorem nullityPrice (p : Valid F) (w : Window B M) {I : Word} (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    2 * (altered F B M).length ≤ ((carriers F B M).length - I.length) *
      ((carriers F B M).length - I.length + 1) := by
  obtain ⟨L,n,t⟩ := exteriorBasis p nd s
  apply Nat.le_trans (alteredQuadratic p w n)
  exact Nat.mul_le_mul (by omega) (by omega)

end Spill
#print axioms Spill.nullityPrice
end
end MC.Cut.Strip.Fold.Triad.Core
