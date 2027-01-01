import LoneLabel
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
variable {M : Mask} {a b : Gate}

private theorem countBy {α : Type} [DecidableEq α] (T : List α) (R : Gate → α → Prop)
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

def tickets (D : List Gate) : List (Gate ⊕ Gate × Gate) :=
  D.map Sum.inl ++ (edges D).map Sum.inr

def paidBy (F : List Gate) (B : Nat → Bool) (M : Mask) (L : List Gate)
    (g : Gate) : Gate ⊕ Gate × Gate → Prop
  | .inl a => LoneLabel F B M L g a
  | .inr e => uses g e

/-- Each equation has either one unique surplus label or a unique pair
    of surplus labels. The slots for these alternatives are disjoint. -/
theorem pairPricing (p : Valid F) (w : Window B M)
    (basis : (sums (L.map (ext M))).Nodup)
    (nd : G.Nodup) (q : ∀ g ∈ G, Pays F B M g) :
    G.length ≤ (surplus F B M L).length + (edges (surplus F B M L)).length := by
  let D := surplus F B M L
  have sub (j) (m : j ∈ D) : j ∈ F := (mx (List.mem_filter.mp m).1).1
  have all (g) (m : g ∈ G) : ∃ t ∈ tickets D, paidBy F B M L g t := by
    obtain ⟨a,t,v⟩ := (q _ m).hasSurplus p w basis
    by_cases u : LoneLabel F B M L g a
    · exact ⟨.inl a,List.mem_append.mpr (.inl (List.mem_map_of_mem t)),u⟩
    have more : ∃ b ∈ D, val b ∈ eqn g ∧ b ≠ a := by
      apply Classical.byContradiction;intro bad
      apply u
      refine ⟨v,?_⟩
      intro j i k
      by_cases z : j ∈ L
      · exact .inl z
      exact .inr (Classical.byContradiction fun e =>
        bad ⟨j,List.mem_filter.mpr ⟨i,decide_eq_true z⟩,k,e⟩)
    obtain ⟨b,e,h,f⟩ := more
    rcases memberEdge e t f with j|j
    · exact ⟨.inr (b,a),List.mem_append.mpr (.inr (List.mem_map_of_mem j)),decide_eq_true ⟨f,h,v⟩⟩
    exact ⟨.inr (a,b),List.mem_append.mpr (.inr (List.mem_map_of_mem j)),decide_eq_true ⟨Ne.symm f,v,h⟩⟩
  have one (g) (m : g ∈ G) (h) (k : h ∈ G) (t) (s : t ∈ tickets D)
      (x : paidBy F B M L g t) (y : paidBy F B M L h t) : g = h := by
    cases t with
    | inl a => exact loneUnique p w basis (q g m) (q h k) x y
    | inr e =>
      have i : e ∈ edges D := by simpa [tickets] using s
      obtain ⟨l,r⟩ := edgeIn i
      exact pairUnique p (q _ m).mem (q _ k).mem (sub _ l) (sub _ r) x y
  have := countBy _ _ nd all one
  simpa [tickets,D] using this

theorem quadraticPrice (p : Valid F) (w : Window B M)
    (basis : (sums (L.map (ext M))).Nodup)
    (nd : G.Nodup) (q : ∀ g ∈ G, Pays F B M g) :
    2 * G.length ≤ (surplus F B M L).length * ((surplus F B M L).length + 1) := by
  have t := pairPricing p w basis nd q
  have e := edgeLength (surplus F B M L)
  rw [Nat.mul_succ];omega

theorem alteredQuadratic (p : Valid F) (w : Window B M)
    (basis : (sums (L.map (ext M))).Nodup) :
    2 * (altered F B M).length ≤
      (surplus F B M L).length * ((surplus F B M L).length + 1) := by
  apply quadraticPrice p w basis (((gatesND p.fr).filter _).filter _)
  intro g m
  obtain ⟨i,c,d,l⟩ := members m
  exact ⟨i,c,d,l⟩

end Spill
#print axioms Spill.alteredQuadratic
end
end MC.Cut.Strip.Fold.Triad.Core
