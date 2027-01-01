import BuyInputs
import RankOneLinks
import RankOneMiss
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

/-- Active mixed gates with a more expensive projected value are never
    roots, regardless of the dimension of the exterior. -/
theorem noRootNeeded (p : Valid F) (w : Window B M) (m : g ∈ needed F B M) :
    ¬ noParent (carriers F B M) g := by
  intro z
  obtain ⟨v,d⟩ := List.mem_filter.mp m
  apply (of_decide_eq_true d).2
  have e := rootPair p w v z
  have i : val g &&& M = g.1 ∨ val g &&& M = g.2 :=
    e.elim (fun h => .inl h.1.symm) (fun h => .inr h.2.symm)
  by_cases a : val g &&& M ∈ stage F
  · exact (outsideOK p B).2.1 (List.mem_cons_of_mem _ a)
  obtain ⟨j,t,u,c,_⟩ := acrossParent p (mx v).1 (mx v).2.1 i a
  rw [←u];exact freePeer t c

theorem rootCount (p : Valid F) (w : Window B M) :
    (roots (carriers F B M)).length + (needed F B M).length ≤ (carriers F B M).length := by
  let D := fun k => decide (noParent (carriers F B M) k)
  have y := (List.filter_append_perm D (carriers F B M)).length_eq
  rw [List.length_append] at y
  have inc : needed F B M ⊆ (carriers F B M).filter (fun k => !D k) := by
    intro j m
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,by simp [D,noRootNeeded p w m]⟩
  have b := subLen (((gatesND p.fr).filter _).filter _) inc
  exact Nat.le_trans (Nat.add_le_add_left b _) (Nat.le_of_eq y)

theorem freePortPrice (p : Least F) (w : Window B M)
    (a : ∀ g ∈ needed F B M, ext M g ∈ free F B) :
    (erased F B M).length ≤ (lostOnPorts F B M).length ∧
      (lostOnPorts F B M).length ≤ (needed F B M).length := by
  have y := bought ⟨p.valid.ok,p.shortest⟩ w (buyReady a) (buyAll p w)
  rw [buyInputs,List.length_map] at y
  refine ⟨?_,y⟩
  have inc : erased F B M ⊆ lostOnPorts F B M := by
    intro j d
    obtain ⟨m,k⟩ := List.mem_filter.mp d
    refine List.mem_filter.mpr ⟨m,?_⟩
    rw [Bool.not_eq_true'] at k ⊢
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨u,v,b⟩ := of_decide_eq_true h
    have f : live F M j := decide_eq_true ⟨u,v,fun l =>
      b (List.mem_append.mpr (.inr ((outsideOK p.valid B).2.1 l)))⟩
    simp [f] at k
  exact subLen (((gatesND p.valid.fr).filter _).filter _) inc

/-- A one-dimensional exterior can be removed by buying a single XOR
    for each mixed port whose projected value is not already available. -/
theorem rankOnePrice (p : Trim.Timely F) (w : Window B M)
    (u : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h) :
    let C := carriers F B M
    let k := (roots C).length
    (erased F B M).length ≤ (lostOnPorts F B M).length ∧
    (lostOnPorts F B M).length ≤ (needed F B M).length ∧
    k + (needed F B M).length ≤ C.length ∧
    C.length + (edges (roots C)).length + (altered F B M).length ≤
      2*k + (edges C).length ∧
    C.length + (altered F B M).length ≤ 3 + (edges C).length := by
  have a : ∀ g ∈ needed F B M, ext M g ∈ free F B := by
    intro g m
    have b := (List.mem_filter.mp m).1
    exact exteriorFree p.toLeast w b (fun j n => u j n g b)
  obtain ⟨y,z⟩ := freePortPrice p.toLeast w a
  have x := rankOneExact (Trim.toReduced p) w u
  have i := rankOneMiss (Trim.toReduced p) w u
  have j := rankOneLinks p.valid w u
  dsimp only at x ⊢
  exact ⟨y,z,rootCount p.valid w,by omega,by omega⟩

end Spill
#print axioms Spill.rankOnePrice
end
end MC.Cut.Strip.Fold.Triad.Core
