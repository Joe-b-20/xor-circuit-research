import BridgeLocal
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask}

/-- A single shared gate forces locality throughout the selected cone,
    including that shared gate. -/
theorem oneCone (p : Least F) (w : Window B M)
    (cap : (F.filter (across F whole B)).length ≤ 1)
    (reach : reaches F B x) (n : x ∉ stage F) : x &&& M = x := by
  obtain ⟨i,s,b,y,t,l⟩ := reach
  have run (z) (d : Leads F x z) (e : path F i z)
      (u : z ∈ stage F ∨ z &&& M = z) : x ∈ stage F ∨ x &&& M = x := by
    induction d with
    | here => exact u
    | @via y g l m a ih =>
      apply ih (Routes.pathParent m a e)
      by_cases v : val g ∈ stage F
      · obtain ⟨j,k⟩ := (stageInfo p.valid.fr).2.2.2.1 _ m v
        left;rcases a with rfl|rfl
        · exact j
        exact k
      by_cases z : reaches F (complement B) (val g)
      · obtain ⟨j,k⟩ := singleAcrossParents p.valid m
          (acrossIff.mpr ⟨v,⟨i,s,b,e⟩,z⟩) cap
        left;rcases a with rfl|rfl
        · exact j
        exact k
      have r : g ∈ remnant F B := List.mem_filter.mpr ⟨m,by
        change (!decide (val g ∈ stage F ∨ reaches F (complement B) (val g))) = true
        simp [v,z]⟩
      obtain ⟨j,k,_⟩ := oneInternal p w cap r
      right;rcases a with rfl|rfl
      · exact j
      exact k
  exact (run y l ⟨y,t,.here⟩ (.inr (w.outputs _ ⟨i,s,b,t⟩))).resolve_left n

theorem oneOnBoth (p : Least F) (w : Window B M) (z : Window (complement B) X)
    (cap : (F.filter (across F whole B)).length ≤ 1)
    (a : across F whole B g) : val g &&& (M &&& X) = val g := by
  obtain ⟨n,h,y⟩ := acrossIff.mp a
  have e : across F whole (complement B) = across F whole B := by
    funext j
    have c : complement (complement B) = B := by funext i;simp [complement]
    apply Bool.eq_iff_iff.mpr
    rw [acrossIff,acrossIff,c];simp [and_comm]
  rw [←BitVec.and_assoc,oneCone p w cap h n,oneCone p z (by rw [e];exact cap) y n]

theorem spreadCut (p : Least F) (w : Window B M)
    (_m : g ∈ F) (u : i ∈ usesAt F g) (b : B (block i))
    (a : val g &&& M ≠ val g) : 2 ≤ (F.filter (across F whole B)).length := by
  obtain ⟨n,j,s,t,h⟩ := of_decide_eq_true (show sees F (block i) g from seenPlace.mpr ⟨i,u,rfl⟩)
  have e : reaches F B (val g) := ⟨j,s,by rw [beq_iff_eq.mp t];exact b,h⟩
  apply Nat.le_of_not_gt;intro z
  exact a (oneCone p w (by omega) e n)

/-- Hence every affected singleton block shares at least two actual gates
    with the rest of the circuit. -/
theorem twoPhysical (p : Least F) (m : r ∈ affected F) (s : r ∈ [2,5,6,7]) :
    2 ≤ (F.filter (across F whole (fun i => i == r))).length := by
  obtain ⟨i,g,t,u,e,a⟩ := of_decide_eq_true (List.mem_filter.mp m).2
  have single : ∀ i ∈ positions, ∀ r ∈ [2,5,6,7], block i = r → i = r := by native_decide
  have full : ∀ r ∈ [2,5,6,7], ∀ j ∈ positions,
      stripe j &&& Lens.window r = 0 ∨ stripe j &&& Lens.window r = stripe j := by native_decide
  have h : Window (fun i => i == r) (Lens.window r) := by
    refine ⟨full _ s,?_⟩
    rintro x ⟨j,k,b,v⟩
    have z := single j k r s (beq_iff_eq.mp b)
    rw [←z];exact Lens.dest k v
  apply spreadCut p h t u (beq_iff_eq.mpr e)
  have j := single i (List.mem_filter.mp u).1 r s e
  rw [←j];exact a
#print axioms twoPhysical
#print axioms oneOnBoth
end
end MC.Cut.Strip.Fold.Triad.Core
