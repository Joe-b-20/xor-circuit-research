import OddClean
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Triple (act)

/-- Count disjoint active and inactive key lists against the total number
    of distinct root keys. Four inactive input keys are included in A
    whenever the caller wants to count only newly computed keys. -/
private theorem roomWith (V : Word) (n : V.Nodup) (v : 35 ≤ V.length)
    (s : V ⊆ (base F).map key) (a : ∀ x ∈ V, act x) (A : List Mask) (nd : A.Nodup)
    (j : A ⊆ (base F).map key) (na : ∀ y ∈ A, ¬act y) :
    A.length + over F + 23 ≤ (F.filter charged).length := by
  have d : (V ++ A).Nodup := by
    refine List.nodup_append.mpr ⟨n,nd,?_⟩
    intro x m y t e
    exact na y t (e ▸ a _ m)
  have sub : V ++ A ⊆ (base F).map key := by
    intro x m
    exact (List.mem_append.mp m).elim (fun u => s u) (fun u => j u)
  have z := countExcess d sub
  rw [List.length_append] at z
  change V.length + A.length + over F ≤
    ((F.filter charged).map val ++ inputs.filter (fun x => !quiet x)).length at z
  rw [List.length_append,List.length_map,
      show (inputs.filter (fun x => !quiet x)).length = 12 by native_decide] at z
  omega

theorem roomHighBound (o : OddClean76 F) (A : List Mask) (nd : A.Nodup)
    (j : A ⊆ (base F).map key) (na : ∀ y ∈ A, ¬act y) :
    A.length + over F + 23 ≤ (F.filter charged).length := by
  obtain ⟨V,n,v,s,a,_⟩ := o.activeKeys
  exact roomWith V n (by omega) s a A nd j na

theorem roomIfOdd (p : Valid F) (o : ¬evenActive F) (A : List Mask) (nd : A.Nodup)
    (j : A ⊆ (base F).map key) (na : ∀ y ∈ A, ¬act y) :
    A.length + over F + 23 ≤ (F.filter charged).length := by
  apply Nat.le_of_not_gt
  intro b
  apply o
  apply (active34 p ?_).2.2
  intro V n s a
  apply Nat.le_of_not_gt
  intro v
  exact Nat.not_le_of_gt b (roomWith V n v s a A nd j na)

theorem roomHigh (_p : Valid F) (o : OddClean76 F) (s : (F.filter charged).length ≤ 35)
    (r : over F = 3) (A : List Mask) (nd : A.Nodup)
    (j : A ⊆ (base F).map key) (na : ∀ y ∈ A, ¬act y) : A.length ≤ 9 := by
  have := roomHighBound o A nd j na
  omega

#print axioms roomHigh
#print axioms roomIfOdd
end MC.Cut.Strip.Fold.Triad.Exterior
