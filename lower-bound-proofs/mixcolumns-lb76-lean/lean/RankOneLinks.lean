import StrictNullity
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
private theorem countLabels {α : Type} [DecidableEq α] (T : List α) (R : Gate → α → Prop)
    (nd : G.Nodup) (all : ∀ g ∈ G, ∃ a ∈ T, R g a)
    (one : ∀ g ∈ G, ∀ h ∈ G, ∀ a ∈ T, R g a → R h a → g = h) :
    G.length ≤ T.length := by
  induction G generalizing T with
  | nil => simp
  | cons g G ih =>
    obtain ⟨a,x,d⟩ := all _ List.mem_cons_self
    have rem : T.erase a ⊆ T := List.erase_subset
    obtain ⟨n,m⟩ := List.nodup_cons.mp nd
    have q : G.length ≤ (T.erase a).length := by
      apply ih _ m
      · intro h u
        obtain ⟨b,y,j⟩ := all _ (List.mem_cons_of_mem _ u)
        have ne : b ≠ a := by
          intro e
          subst b
          exact n ((one _ (List.mem_cons_of_mem _ u) _ List.mem_cons_self a x j d) ▸ u)
        exact ⟨b,(List.mem_erase_of_ne ne).mpr y,j⟩
      intro i l j y b k
      exact one _ (List.mem_cons_of_mem _ l) _ (List.mem_cons_of_mem _ y) b (rem k)
    rw [List.length_erase_of_mem x] at q
    have := List.length_pos_of_mem x
    rw [List.length_cons];omega

private theorem linkedUse (p : Valid F) (mg : g ∈ F)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (eq : ext M a = ext M b) (d : uses g (a,b)) : Linked F M a b := by
  obtain ⟨ne,u,v⟩ := of_decide_eq_true d
  have neq : val a ≠ val b := fun e => ne (sameGate p.fr (mx mb).1 (mx ma).1 e)
  refine ⟨eq,?_⟩
  by_cases h : g = a
  · subst g
    exact .inr (.inl (by simpa [eqn,Child,Ne.symm neq] using v))
  by_cases j : g = b
  · subst g
    exact .inl (by simpa [eqn,Child,neq] using u)
  have r : val a ≠ val g := fun f => h (sameGate p.fr (mx ma).1 mg f.symm)
  have s : val b ≠ val g := fun f => j (sameGate p.fr (mx mb).1 mg f.symm)
  right;right;refine ⟨g,mg,?_⟩
  simp [eqn,r,s] at u v
  unfold EitherGate
  grind

/-- If the entire exterior space is a line, every changed shared equation
    pays for an actual edge on that line. -/
theorem rankOneLinks (p : Valid F) (w : Window B M)
    (z : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h) :
    (altered F B M).length +
      ((edges (carriers F B M)).filter (fun e => decide (¬Linked F M e.1 e.2))).length ≤
    (edges (carriers F B M)).length := by
  let D := fun e : Gate × Gate => decide (¬Linked F M e.1 e.2)
  let E := edges (carriers F B M)
  let T := E.filter (fun e => !D e)
  have all (g : Gate) (m : g ∈ altered F B M) : ∃ a ∈ T, uses g a := by
    obtain ⟨k,c,u,r⟩ := members m
    obtain ⟨a,ma,b,mb,d⟩ := paymentPair p w k c u r
    obtain ⟨n,v,l⟩ := of_decide_eq_true d
    have link := linkedUse p k ma mb (z _ ma _ mb) d
    rcases memberEdge ma mb n with j|j
    · exact ⟨(a,b),List.mem_filter.mpr ⟨j,by simp [D,link]⟩,d⟩
    exact ⟨(b,a),List.mem_filter.mpr ⟨j,by simp [D,link.flip]⟩,
      decide_eq_true ⟨Ne.symm n,l,v⟩⟩
  have one (g : Gate) (mg : g ∈ altered F B M) (h : Gate) (mh : h ∈ altered F B M)
      (a : Gate × Gate) (ma : a ∈ T) (u : uses g a) (v : uses h a) : g = h := by
    obtain ⟨j,k⟩ := edgeIn (List.mem_filter.mp ma).1
    exact pairUnique p (members mg).1 (members mh).1 (mx j).1 (mx k).1 u v
  have n : (altered F B M).Nodup := ((gatesND p.fr).filter _).filter _
  have c := countLabels T (fun g e => uses g e) n all one
  have t := (List.filter_append_perm D E).length_eq
  rw [List.length_append] at t
  change (E.filter D).length + T.length = E.length at t
  change (altered F B M).length + (E.filter D).length ≤ E.length
  omega

end Spill
#print axioms Spill.rankOneLinks
end
end MC.Cut.Strip.Fold.Triad.Core
