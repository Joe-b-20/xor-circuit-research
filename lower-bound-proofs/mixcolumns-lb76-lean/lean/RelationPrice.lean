import MarkedEquations
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Relation
open MC.Innovations (sums)
open Spill
variable {S : List Gate} {a b : Gate}
variable {M N : Mask} {I : Word}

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

def issued (S : List Gate) (L : List Gate)
    (g : Gate) : Gate ⊕ Gate × Gate → Prop
  | .inl a => Solo S L g a
  | .inr e => Spill.uses g e

/-- Each equation has either one unique surplus label or a unique pair
    of surplus labels. The slots for these alternatives are disjoint. -/
theorem markPairs (p : Valid F) (sub : S ⊆ F)
    (basis : (sums (L.map (ext M))).Nodup)
    (nd : G.Nodup) (q : ∀ g ∈ G, Marked F S M g) :
    G.length ≤ (rest S L).length + (Spill.edges (rest S L)).length := by
  let D := rest S L
  have selected (j) (m : j ∈ D) : j ∈ F := sub (List.mem_filter.mp m).1
  have all (g) (m : g ∈ G) : ∃ t ∈ Spill.tickets D, issued S L g t := by
    obtain ⟨a,t,v⟩ := (q _ m).hasSurplus basis
    by_cases u : Solo S L g a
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
  have one (g) (m : g ∈ G) (h) (k : h ∈ G) (t) (s : t ∈ Spill.tickets D)
      (x : issued S L g t) (y : issued S L h t) : g = h := by
    cases t with
    | inl a => exact soloUnique p sub basis (q g m) (q h k) x y
    | inr e =>
      have i : e ∈ Spill.edges D := by simpa [Spill.tickets] using s
      obtain ⟨l,r⟩ := edgeIn i
      exact pairUnique p (q _ m).mem (q _ k).mem (selected _ l) (selected _ r) x y
  have := countBy _ _ nd all one
  simpa [Spill.tickets,D] using this

theorem markBudget (p : Valid F) (sub : S ⊆ F)
    (basis : (sums (L.map (ext M))).Nodup)
    (nd : G.Nodup) (q : ∀ g ∈ G, Marked F S M g) :
    2 * G.length ≤ (rest S L).length * ((rest S L).length + 1) := by
  have t := markPairs p sub basis nd q
  have e := edgeLength (rest S L)
  rw [Nat.mul_succ];omega

theorem reducedBasis (nod : S.Nodup) {I : Word} (nd : (sums I).Nodup)
    (s : I ⊆ sums ((S).map (ext M))) :
    ∃ L : List Gate, (sums (L.map (ext M))).Nodup ∧
      (rest S L).length + I.length ≤ (S).length := by
  obtain ⟨L,m,n,t⟩ := basisOf M (S)
  have r := subLen nd (Innovations.included (s.trans (Innovations.included t)))
  rw [Innovations.sumsize,Innovations.sumsize,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2),List.length_map] at r
  refine ⟨L,n,?_⟩
  have dn : (S).Nodup := nod
  let D := fun g : Gate => decide (g ∉ L)
  have u := (List.filter_append_perm D (S)).length_eq
  rw [List.length_append] at u
  have b : L.length ≤ ((S).filter fun g => !D g).length := by
    apply subLen (m.nodup dn)
    intro g j
    exact List.mem_filter.mpr ⟨m.subset j,by simp [D,j]⟩
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans r b) _) (Nat.le_of_eq u)


theorem price (p : Valid F) (sub : S ⊆ F) (ns : S.Nodup) (ng : G.Nodup)
    (q : ∀ g ∈ G, Marked F S M g) (nd : (sums I).Nodup)
    (s : I ⊆ sums (S.map (ext M))) :
    2 * G.length ≤ (S.length - I.length) * (S.length - I.length + 1) := by
  obtain ⟨L,n,t⟩ := reducedBasis ns nd s
  apply Nat.le_trans (markBudget p sub n ng q)
  exact Nat.mul_le_mul (by omega) (by omega)

end Relation
end
end MC.Cut.Strip.Fold.Triad.Core
