import OneRelation
import UniqueImpossible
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

/-- The first two dependencies cannot be replaced by one, no matter how
    many additional independent exterior directions the cut uses. -/
theorem twoRelations (p : Trim.Timely F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    I.length + 2 ≤ (carriers F B M).length := by
  apply Nat.le_of_not_gt
  intro k
  have cap : (carriers F B M).length ≤ I.length + 1 := by omega
  have y := displace p.toLeast w r n bad
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt y)
  obtain ⟨a,b,c,d⟩ := members m
  have u := oneRelation p.valid w nd s cap a b c d
  have e : (altered F B M).length ≤ 1 := by
    apply subLen (ys:=[g]) (((gatesND p.valid.fr).filter _).filter _)
    intro j h
    obtain ⟨t,o,l,v⟩ := members h
    exact List.mem_singleton.mpr (u j t o l v)
  have er : (erased F B M).length = 0 := by omega
  apply notUnique p w r n bad u
  rcases payment p.valid w a b c d with ⟨i,mi,j,mj,ne,eq,h⟩|⟨i,mi,j,mj,q,mq,ne,l,v,_,eq⟩
  · exact pairPorts p.toLeast w er (freePair p.valid mj h) (pairSpare p.valid nd s cap mi mj ne eq)
  have rel : val q = val i ^^^ val j := by rw [←l,←v];rfl
  exact triplePorts p.toLeast w er mi mj mq rel (tripleSpare p.valid nd s cap mi mj mq ne eq.symm)

/-- A condition involving only shared gates and their labels. -/
theorem nullity (p : Trim.Timely F) (w : Window B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (h : 0 < (carriers F B M).length) : I.length + 2 ≤ (carriers F B M).length := by
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos h
  obtain ⟨_,f,_,ne⟩ := mx m
  obtain ⟨n,r,_⟩ := acrossIff.mp f
  exact twoRelations p w r n (fun e => ne (by unfold ext;bv_decide)) nd s

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
