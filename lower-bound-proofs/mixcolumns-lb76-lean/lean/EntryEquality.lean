import RankPrice
import UnionTight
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
variable {M : Mask} {I : Word}

theorem paidSubset (F : List Gate) (B : Nat → Bool) (M : Mask) :
    F.filter (paidMix F B M) ⊆ (carriers F B M).filter (twoInputs M) := by
  intro g m
  obtain ⟨n,q⟩ := List.mem_filter.mp m
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp q
  obtain ⟨l,r,_⟩ := of_decide_eq_true b
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨n,a⟩,decide_eq_true ⟨l,r⟩⟩

theorem rankAndLive (p : Valid F) (w : Window B M)
    (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    I.length + (F.filter (paidMix F B M)).length ≤ (carriers F B M).length :=
  Nat.le_trans (Nat.add_le_add_left
    (subLen ((gatesND p.fr).filter _) (paidSubset F B M)) _) (rankAndPairs p w nd s)

/-- If the exterior rank and a lower bound on paid copies exhaust all
    carriers, then the entries form a basis and every other carrier is live. -/
theorem exactEntries (p : Valid F) (w : Window B M)
    (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (full : (carriers F B M).length ≤ I.length + (F.filter (paidMix F B M)).length) :
    (entries F B M).length = I.length ∧
    (sums ((entries F B M).map (ext M))).Nodup ∧
    (∀ g ∈ carriers F B M, g.1 &&& M ≠ 0 → g.2 &&& M ≠ 0 → live F M g) := by
  have split (L : List Gate) : (L.filter (fun g => !twoInputs M g)).length +
      (L.filter (twoInputs M)).length = L.length := by
    induction L with
    | nil => rfl
    | cons g L ih =>
      rw [List.filter_cons,List.filter_cons]
      cases k : twoInputs M g <;> simp <;> omega
  have u : (entries F B M).length + ((carriers F B M).filter (twoInputs M)).length =
      (carriers F B M).length := split _
  have v : I.length + ((carriers F B M).filter (twoInputs M)).length ≤
      (carriers F B M).length := rankAndPairs p w nd s
  have d := (gatesND p.fr).filter (paidMix F B M)
  have h := subLen d (paidSubset F B M)
  have a : (entries F B M).length = I.length := by omega
  refine ⟨a,?_,?_⟩
  · have q := Innovations.included (s.trans (spanEntries p w))
    exact (permOfLen nd q (by rw [Innovations.sumsize,Innovations.sumsize,List.length_map,a];exact Nat.le_refl _)).nodup_iff.mp nd
  intro g m l r
  have q := permOfLen d (paidSubset F B M) (by omega)
  have k := q.mem_iff.mpr (List.mem_filter.mpr ⟨m,decide_eq_true ⟨l,r⟩⟩ : g ∈
    (carriers F B M).filter (twoInputs M))
  exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp k).2).2

/-- Equality in the physical price bound rigidly determines all entry
    directions, the exact number of paid gates and every live carrier. -/
theorem tightRank (p : Minimum F) (w : Window B M)
    (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (eq : (erased F B M).length + I.length = (carriers F B M).length) :
    (F.filter (paidMix F B M)).length = (erased F B M).length ∧
    (entries F B M).length = I.length ∧
    (sums ((entries F B M).map (ext M))).Nodup ∧
    (∀ g ∈ carriers F B M, g.1 &&& M ≠ 0 → g.2 &&& M ≠ 0 → live F M g) := by
  have v := MinimumValid p
  obtain ⟨G,c,_,h⟩ := physicalPrice v w
  have := p.2 G c
  have j := rankAndLive v w nd s
  exact ⟨by omega,exactEntries v w nd s (by omega)⟩

end Spill
#print axioms Spill.tightRank
#print axioms Spill.rankAndLive
#print axioms Spill.exactEntries
end
end MC.Cut.Strip.Fold.Triad.Core
