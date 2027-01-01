import EarlyLink
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {a b c : Gate}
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

def roots (C : List Gate) := C.filter (fun j => decide (noParent C j))

def rootCost (F : List Gate) (M : Mask) (C : List Gate) (e : Gate × Gate) :=
  decide (¬ Linked F M e.1 e.2 ∧ noParent C e.1)

theorem rootsCost (p : Reduced F) (w : Window B M) :
    (edges (roots (carriers F B M))).length ≤
      ((edges (carriers F B M)).filter (rootCost F M (carriers F B M))).length := by
  let C := carriers F B M
  let R := fun j => decide (noParent C j)
  let P := rootCost F M C
  have charge (a) (ma : a ∈ C) (ra : R a) (b) (mb : b ∈ C) (rb : R b) :
      P (a,b) := by
    have z := of_decide_eq_true ra
    have y := of_decide_eq_true rb
    refine decide_eq_true ⟨?_,z⟩
    intro h
    obtain ⟨eq,j⟩ := h
    obtain ⟨g,m,s⟩ := (j.resolve_left (y a ma)).resolve_left (z b mb)
    have l := rootPair p.valid w ma z
    have r := rootPair p.valid w mb y
    rw [eq] at l
    exact p.noTriangle _ (mx ma).1 _ (mx mb).1 _ m _ _ _ l r s
  suffices ∀ T : List Gate, T ⊆ C →
      (edges (T.filter R)).length ≤ ((edges T).filter P).length from this C (List.Subset.refl _)
  intro T
  induction T with
  | nil => simp [edges]
  | cons a T ih =>
    intro s
    obtain ⟨ma,d⟩ := List.cons_subset.mp s
    have y := ih d
    rw [List.filter_cons,edges,List.filter_append,List.length_append]
    split
    next z =>
      rw [edges,List.length_append,List.length_map,List.filter_map,List.length_map]
      have k : (T.filter R).length ≤ (T.filter (fun b => P (a,b))).length := by
        rw [←List.filter_eq_self.mpr (show ∀ b ∈ T.filter R, P (a,b) from by
          intro b i;obtain ⟨m,q⟩ := List.mem_filter.mp i;exact charge a ma z b (d m) q)]
        rw [List.filter_filter]
        have e : T.filter (fun b => P (a,b) && R b) = (T.filter (fun b => P (a,b))).filter R := by
          rw [List.filter_filter]
          apply List.filter_congr; intro g _; exact Bool.and_comm _ _
        rw [e]
        exact List.length_filter_le _ _
      exact Nat.add_le_add k y
    omega

def nonRootCost (F : List Gate) (M : Mask) (C : List Gate) (e : Gate × Gate) :=
  decide (¬ Linked F M e.1 e.2 ∧ ¬ noParent C e.1)

theorem nonRootsCost (p : Reduced F)
    (u : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h) :
    let C := carriers F B M
    (C.filter (fun j => !decide (noParent C j))).length ≤
      (roots C).length + ((edges C).filter (nonRootCost F M C)).length := by
  let C := carriers F B M
  let D := (edges C).filter (nonRootCost F M C)
  let T : List (Gate ⊕ Gate × Gate) := (roots C).map Sum.inl ++ D.map Sum.inr
  let R : Gate → Gate ⊕ Gate × Gate → Prop := fun g t => match t with
    | .inl a => earlyLink F M C g ∧ Child a g
    | .inr e => e.1 = g
  have k : T.length = (roots C).length + D.length := by simp [T]
  change _ ≤ (roots C).length + D.length
  rw [←k]
  apply countBy T R (((gatesND p.valid.fr).filter _).filter _)
  · intro g i
    obtain ⟨m,z⟩ := List.mem_filter.mp i
    have bad : ¬ noParent C g := by simpa using z
    by_cases e : earlyLink F M C g
    · have ex : ∃ a ∈ C, Child a g := by
        apply Classical.byContradiction;intro no
        exact bad (fun a y h => no ⟨a,y,h⟩)
      obtain ⟨a,ma,x⟩ := ex
      have j : a ∈ roots C := List.mem_filter.mpr ⟨ma,decide_eq_true (firstParent p u ma m e x)⟩
      exact ⟨.inl a,List.mem_append.mpr (.inl (List.mem_map_of_mem j)),e,x⟩
    have ex : ∃ b, (g,b) ∈ edges C ∧ ¬ Linked F M g b := by
      apply Classical.byContradiction;intro no
      exact e (fun b j => Classical.byContradiction fun d => no ⟨b,j,d⟩)
    obtain ⟨b,i,n⟩ := ex
    have t : (g,b) ∈ D := List.mem_filter.mpr ⟨i,decide_eq_true ⟨n,bad⟩⟩
    exact ⟨.inr (g,b),List.mem_append.mpr (.inr (List.mem_map_of_mem t)),rfl⟩
  intro g i h j t l x y
  cases t with
  | inl a =>
    have ma : a ∈ roots C := by simpa [T] using l
    exact firstUnique p u (List.mem_filter.mp ma).1 (List.mem_filter.mp i).1
      (List.mem_filter.mp j).1 x.1 y.1 x.2 y.2
  | inr e =>
    change e.1 = g at x
    change e.1 = h at y
    exact x.symm.trans y
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
