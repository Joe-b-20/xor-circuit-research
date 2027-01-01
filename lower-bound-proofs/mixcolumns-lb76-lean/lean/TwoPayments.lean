import RootInterior
import PayTriangle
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
theorem noLinkedTriple (p : Trim.Timely F) (w : Window B M)
    (q : LinkedTriple F B M a b c) : False := by
  have d := q.ab
  have e := q.ac
  have f := q.bc
  apply noClique (L:=[a,b,c]) p w (by simp [q.ma,q.mb,q.mc]) (by simp)
    (by simp [d,e,f]) _ q.all
  intro x l y r ne
  have xa := q.i
  have xb := q.j
  have xc := q.k
  have ya := q.i.flip
  have yb := q.j.flip
  have yc := q.k.flip
  simp at l r
  grind

/-- Nullity at most two forbids even three changed equations with nonzero
    projections. They would give a linked triple of mixed carriers. -/
theorem twoPayments (p : Trim.Timely F) (w : Window B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length + 2)
    (d : L.Nodup) (pay : ∀ g ∈ L, Pays F B M g) : L.length ≤ 2 := by
  match L with
  | [] | [_] | [_,_] => simp
  | a::b::c::T =>
    have ma := pay a (by simp)
    have mb := pay b (by simp)
    have mc := pay c (by simp)
    simp at d
    obtain ⟨x,y,z,q⟩ := paymentTriangle p.valid w nd s cap ma mb mc d.1.1 d.1.2.1 d.2.1.1
    exact False.elim (noLinkedTriple p w q)

theorem twoAltered (p : Trim.Timely F) (w : Window B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length + 2) :
    (altered F B M).length ≤ 2 := by
  apply twoPayments p w nd s cap (((gatesND p.valid.fr).filter _).filter _)
  intro g m
  obtain ⟨a,b,c,d⟩ := members m
  exact ⟨a,b,c,d⟩

theorem oneErasure (p : Trim.Timely F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length + 2) :
    (erased F B M).length ≤ 1 := by
  have := twoAltered p w nd s cap
  have := displace p.toLeast w r n bad
  omega

end Spill
#print axioms Spill.twoPayments
#print axioms Spill.oneErasure
end
end MC.Cut.Strip.Fold.Triad.Core
