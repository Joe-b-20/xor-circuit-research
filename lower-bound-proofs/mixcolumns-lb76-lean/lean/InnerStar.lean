import HiddenStar
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M T : Mask} {a b c : Gate} {f : Mask → Mask}

theorem foreignRead (d : g ∈ remnant F B) (z : x &&& M = 0)
    (h : x = g.1 ∨ x = g.2) : g ∈ erased F B M := by
  apply List.mem_filter.mpr
  refine ⟨d, ?_⟩;rw [Bool.not_eq_true'];apply Bool.eq_false_iff.mpr
  intro k
  obtain ⟨l,r,_⟩ := of_decide_eq_true k
  rcases h with rfl|rfl <;> contradiction

theorem remnantInc (b : B r) : remnant F (singleBlock r) ⊆ remnant F B := by
  intro g m
  obtain ⟨u,q⟩ := List.mem_filter.mp m
  have k : ¬ wanted F (complement (singleBlock r)) g := by
    change (!wanted F (complement (singleBlock r)) g) = true at q;simpa using q
  refine List.mem_filter.mpr ⟨u,?_⟩
  change (!wanted F (complement B) g) = true
  rw [Bool.not_eq_true'];apply Bool.eq_false_iff.mpr
  intro t
  apply k;apply decide_eq_true
  rcases of_decide_eq_true t with v|⟨i,s,d,y⟩
  · exact .inl v
  have n : block i ≠ r := by intro j;simp [complement,j,b] at d
  exact .inr ⟨i,s,by simp [singleBlock,complement,n],y⟩

theorem childRemnant (p : Valid F) (t : a ∈ remnant F B) (m : g ∈ F)
    (j : Child a g) : g ∈ remnant F B := by
  obtain ⟨u,q⟩ := List.mem_filter.mp t
  have k : ¬ wanted F (complement B) a := by
    change (!wanted F (complement B) a) = true at q;simpa using q
  refine List.mem_filter.mpr ⟨m,?_⟩
  change (!wanted F (complement B) g) = true
  rw [Bool.not_eq_true'];apply Bool.eq_false_iff.mpr
  intro d
  apply k;apply decide_eq_true
  rcases of_decide_eq_true d with e|e
  · obtain ⟨l,r⟩ := (stageInfo p.fr).2.2.2.1 _ m e
    left;rcases j with t|t <;> rw [t] <;> assumption
  obtain ⟨l,r⟩ := follow m e
  right;rcases j with t|t <;> rw [t] <;> assumption

structure Inner (F : List Gate) (r : Nat) (M : Mask) (a : Gate) : Prop where
  root : a ∈ carriers F (singleBlock r) M
  cap : (carriers F (singleBlock r) M).length ≤ 3
  same : ∀ g ∈ carriers F (singleBlock r) M, ext M g = ext M a
  incoming : ∀ g ∈ carriers F (singleBlock r) M, g ≠ a →
    ∃ j ∈ carriers F (singleBlock r) M, Child j g
  noPort : ¬port F (singleBlock r) (ext M a)
  noClean : ∀ g ∈ F, ∀ j ∈ carriers F (singleBlock r) M,
    EitherGate g (val j) (ext M a) → False

theorem innerOfThree (p : Timely F) (w : Window (singleBlock r) M) (b : B r)
    (e : (erased F B M).length ≤ 1)
    (sub : carriers F (singleBlock r) M ⊆ remnant F B)
    (k : (carriers F (singleBlock r) M).length = 3) :
    ∃ a, Inner F r M a := by
  let L := carriers F (singleBlock r) M
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < L.length by unfold L;omega)
  obtain ⟨a,t,lo⟩ := smallest (fun j => j ∈ L) (fun j => stamp F (val j)) g m
  have d := rootPair p.valid w t (by
    intro j h u
    have y := lo j h
    have z := stampEarly p.valid.ok.1 p.valid.fr (mx t).1
    rcases u with i|i <;> rw [i] at y <;> omega)
  have r1 : EitherGate a (val a &&& M) (ext M a) := d
  have h : ext M a &&& M = 0 := by unfold ext;bv_decide
  have ka := foreignRead (sub t) h r1.swap.left
  have uniq (j : Gate) (u : j ∈ remnant F B)
      (l : ext M a = j.1 ∨ ext M a = j.2) : j = a := by
    apply Classical.byContradiction;intro no
    have m1 := foreignRead u h l
    have z : 2 ≤ (erased F B M).length := subLen (xs:=[j,a])
      (by simp [no]) (by simp [ka,m1])
    omega
  obtain ⟨n,y,z⟩ := acrossIff.mp (mx t).2.1
  have v := (mx t).2.2.2
  obtain ⟨T,_,f⟩ := uniformThree p w (by omega) y n (fun j => v (by unfold ext;bv_decide))
  have same (g) (u : g ∈ L) : ext M g = ext M a := (f g u).trans (f a t).symm
  refine ⟨a,t,by omega,same,?_,?_,?_⟩
  · intro j u n
    apply Classical.byContradiction;intro no
    have r2 : EitherGate j (val j &&& M) (ext M j) := rootPair p.valid w u
       (fun k l q => no ⟨k,l,q⟩)
    rw [same _ u] at r2
    exact n (uniq j (sub u) r2.swap.left)
  · rintro ⟨_,j,u,l⟩
    have eq := uniq j (remnantInc b u) l
    subst j
    have y := (List.mem_filter.mp u).2
    have q : wanted F (complement (singleBlock r)) a := decide_eq_true (.inr z)
    change (!wanted F (complement (singleBlock r)) a) = true at y
    simp [q] at y
  intro j m k u q
  have v := uniq j (childRemnant p.valid (sub u) m q.left) q.swap.left
  subst j
  have eq := q.result
  have ne := (mx u).2.2.2
  have ae := same k u
  unfold ext at eq ne ae
  bv_decide
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
