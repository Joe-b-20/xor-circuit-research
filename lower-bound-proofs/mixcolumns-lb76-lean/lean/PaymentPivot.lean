import SpillUnique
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
variable {M : Mask} {a b c : Gate}

/-- All three values of a paid equation project to nonzero vectors.
    Any one supporting a bit outside the window is a carrier. -/
theorem paymentWire (p : Valid F) (w : Window B M) (m : g ∈ F)
    (ac : across F whole B g) (d : mustPay M g) (l : val g &&& M ≠ 0)
    (u : x ∈ eqn g) (e : x &&& ~~~M ≠ 0) :
    ∃ a ∈ carriers F B M, val a = x := by
  have n : x &&& M ≠ x := by bv_decide
  obtain ⟨i,j,_⟩ := of_decide_eq_true d
  simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl
  · obtain ⟨a,v,k,_⟩ := mixedParent p w m ac (.inl rfl) n i
    exact ⟨a,v,k⟩
  · obtain ⟨a,v,k,_⟩ := mixedParent p w m ac (.inr rfl) n j
    exact ⟨a,v,k⟩
  exact ⟨g,mix m ac l n,rfl⟩

/-- There are two distinct carrier labels in each paid equation. -/
theorem paymentPair (p : Valid F) (w : Window B M) (m : g ∈ F)
    (ac : across F whole B g) (d : mustPay M g) (l : val g &&& M ≠ 0) :
    ∃ a ∈ carriers F B M, ∃ b ∈ carriers F B M, uses g (a,b) := by
  obtain ⟨i,j,k⟩ := of_decide_eq_true d
  have t (x y : Mask) (mx : x ∈ eqn g) (my : y ∈ eqn g)
      (ex : x &&& ~~~M ≠ 0) (ey : y &&& ~~~M ≠ 0) (n : x ≠ y) :
      ∃ a ∈ carriers F B M, ∃ b ∈ carriers F B M, uses g (a,b) := by
    obtain ⟨a,s,rfl⟩ := paymentWire p w m ac d l mx ex
    obtain ⟨b,z,rfl⟩ := paymentWire p w m ac d l my ey
    exact ⟨a,s,b,z,decide_eq_true ⟨fun r => n (congrArg val r),mx,my⟩⟩
  by_cases y : g.1 &&& ~~~M = 0
  · apply t g.2 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  by_cases z : g.2 &&& ~~~M = 0
  · apply t g.1 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  exact t _ _ (by simp [eqn]) (by simp [eqn]) y z (by unfold val at l;bv_decide)

/-- Distinct equations cannot share two labels. Therefore each payment
    has a carrier label absent from any one other equation. -/
theorem privatePivot (p : Valid F) (w : Window B M) (m : g ∈ F)
    (ac : across F whole B g) (d : mustPay M g) (l : val g &&& M ≠ 0)
    (u : h ∈ F) (ne : g ≠ h) :
    ∃ a ∈ carriers F B M, val a ∈ eqn g ∧ val a ∉ eqn h := by
  obtain ⟨a,ma,b,mb,q⟩ := paymentPair p w m ac d l
  obtain ⟨r,i,j⟩ := of_decide_eq_true q
  by_cases v : val a ∈ eqn h
  · refine ⟨b,mb,j,fun f => ?_⟩
    exact ne (pairUnique p m u (mx ma).1 (mx mb).1 q (decide_eq_true ⟨r,v,f⟩))
  exact ⟨a,ma,i,v⟩

/-- The other two labels suffice to produce the pivot's exterior.
    A second omitted carrier outside the equation cannot interfere. -/
theorem pivotRank (p : Valid F) (w : Window B M) (m : g ∈ F)
    (ac : across F whole B g) (d : mustPay M g) (l : val g &&& M ≠ 0)
    (x : val a ∈ eqn g) (y : val b ∉ eqn g) :
    ext M a ∈ sums (((carriers F B M).filter (fun j => j != a && j != b)).map (ext M)) := by
  let S := ((carriers F B M).filter (fun j => j != a && j != b)).map (ext M)
  have t (z : Mask) (n : z ∈ eqn g) (u : z ≠ val a) : z &&& ~~~M ∈ sums S := by
    by_cases q : z &&& ~~~M = 0
    · rw [q];exact Innovations.zero _
    obtain ⟨j,v,rfl⟩ := paymentWire p w m ac d l n q
    have ne : j ≠ a := fun r => u (congrArg val r)
    have nb : j ≠ b := fun r => y (r ▸ n)
    exact MC.Reverse.memberSum (List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨v,by simp [ne,nb]⟩,rfl⟩)
  have join (z t' : Mask) (i : z ∈ eqn g) (j : t' ∈ eqn g) (q : z ≠ val a)
      (r : t' ≠ val a) (e : val a = z ^^^ t') : ext M a ∈ sums S := by
    rw [show ext M a = (z &&& ~~~M) ^^^ (t' &&& ~~~M) by unfold ext;bv_decide]
    exact Innovations.add (t _ i q) (t _ j r)
  obtain ⟨i,j,_⟩ := of_decide_eq_true d
  simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at x
  rcases x with u|u|u
  · apply join g.2 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  · apply join g.1 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  apply join g.1 g.2 (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide

end Spill
#print axioms Spill.privatePivot
#print axioms Spill.pivotRank
end
end MC.Cut.Strip.Fold.Triad.Core
