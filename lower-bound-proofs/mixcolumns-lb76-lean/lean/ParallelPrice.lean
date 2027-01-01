import RelationPrice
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

/-- The two projects differ exactly on this label's exterior. -/
def agree (M N : Mask) := ~~~(M ^^^ N)
theorem delta (M N x : Mask) :
    x &&& ~~~(agree M N) = diff M N x := by unfold agree diff;bv_decide

theorem marked (p : Valid F) (w : Window B M) (z : Window (complement B) N)
    (h : g ∈ F.filter (differing F B M N byPair)) :
    Relation.Marked F (support F B M N) (agree M N) g := by
  obtain ⟨m,t⟩ := List.mem_filter.mp h
  obtain ⟨q,v⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨a,b,c,d⟩ := sideInfo q
  have nonzero {x : Mask} (e : visible M N x) : x ≠ 0 := by intro f; exact e.1 (by simp [f])
  refine ⟨m,⟨nonzero b,nonzero c,nonzero d⟩,?_,?_⟩
  · rw [delta,delta]
    have ne : shift M g ≠ shift N g := by simpa [byPair] using v
    unfold shift at ne
    simp only [ne_eq,Prod.mk.injEq] at ne
    unfold diff;bv_decide
  intro x j l
  rw [delta] at l
  have part (e : x = g.1 ∨ x = g.2) (i : visible M N x) :
      ∃ k ∈ support F B M N, val k = x := by
    obtain ⟨k,r,f,t,_⟩ := acrossParent p m a e (fun u => l (stageAgreement p w z u i))
    exact ⟨k,supported r t (f.symm ▸ i) (f.symm ▸ l),f⟩
  simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at j
  rcases j with rfl|rfl|rfl
  · exact part (.inl rfl) b
  · exact part (.inr rfl) c
  exact ⟨g,supported m a d l,rfl⟩

theorem quadratic (p : Valid F) (w : Window B M) (z : Window (complement B) N)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((support F B M N).map (joint M N))) :
    let d := (support F B M N).length - I.length
    2 * changed F B M N ≤ d * (d+1) := by
  have eq : joint M N = ext (agree M N) := by funext g;exact (delta _ _ _).symm
  rw [eq] at s
  exact Relation.price p (fun _ m => (supportInfo m).1) ((gatesND p.fr).filter _)
    ((gatesND p.fr).filter _) (fun _ m => marked p w z m) nd s

/-- Necessary conditions on every split and both input windows together. -/
theorem bounds (p : Least F) (w : Window B M) (z : Window (complement B) N)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((support F B M N).map (joint M N))) :
    let d := (support F B M N).length - I.length
    D F B M N ≤ V F B M N ∧ I.length + V F B M N ≤ (support F B M N).length ∧
      2 * changed F B M N ≤ d * (d+1) ∧
      ((leaks F B M ∨ leaks F (complement B) N) →
        D F B M N < changed F B M N ∧ 1 ≤ d ∧ (2 ≤ D F B M N → 2 ≤ d)) := by
  obtain ⟨G,c,_,t⟩ := reconstruct p.valid w z
  have q := p.shortest G c
  have k := quadratic p.valid w z nd s
  refine ⟨by omega,jointRank p.valid w z nd s,k,?_⟩
  intro h
  have l := strict p w z h
  refine ⟨l,?_,?_⟩
  · apply Nat.le_of_not_gt;intro e
    have y : (support F B M N).length - I.length = 0 := by omega
    dsimp only at k
    rw [y] at k;omega
  intro e
  apply Nat.le_of_not_gt;intro f
  dsimp only at k
  have y : (support F B M N).length - I.length ≤ 1 := by omega
  have j := Nat.mul_le_mul y (Nat.add_le_add_right y 1)
  omega
end Parallel
end
end MC.Cut.Strip.Fold.Triad.Core
