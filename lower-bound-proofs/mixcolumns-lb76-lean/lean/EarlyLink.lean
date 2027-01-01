import NoDirect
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
private theorem chronology (wf : wellFormed F) (fr : Fresh F) :
    F.Pairwise (fun a b => a ≠ b ∧ ¬Child a b) := by
  induction F with
  | nil => simp
  | cons h F ih =>
    have k := (wf_cons.mp wf).2
    refine List.pairwise_cons.mpr ⟨?_,ih k fr.2⟩
    intro g m
    have a := allWires k m (by simp [eqn] : g.1 ∈ eqn g)
    have b := allWires k m (by simp [eqn] : g.2 ∈ eqn g)
    have r := allWires k m (by simp [eqn] : val g ∈ eqn g)
    constructor
    · intro e
      exact fr.1 (e.symm ▸ r)
    rintro (e|e)
    · exact fr.1 (e.symm ▸ a)
    exact fr.1 (e.symm ▸ b)


def noParent (C : List Gate) (a : Gate) := ∀ j ∈ C, ¬ Child j a
def earlyLink (F : List Gate) (M : Mask) (C : List Gate) (a : Gate) :=
  ∀ j, (a,j) ∈ edges C → Linked F M a j

private theorem edgeRight {a b : Gate} (t : L.Pairwise (fun i j => i ≠ j ∧ ¬ Child i j))
    (m : (a,b) ∈ edges L) : a ≠ b ∧ ¬ Child a b := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp t
    rcases List.mem_append.mp m with r|r
    · obtain ⟨k,i,e⟩ := List.mem_map.mp r
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact u k i
    exact ih v r

private theorem before (p : Valid F)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (c : Child a b) : (b,a) ∈ edges (carriers F B M) := by
  have ne : b ≠ a := fun e => irreflexive p (mx ma).1 (e ▸ c)
  exact (memberEdge mb ma ne).resolve_right (fun h =>
    (edgeRight (List.Pairwise.filter _ (chronology p.ok.1 p.fr)) h).2 c)

theorem firstParent (p : Reduced F)
    (u : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (e : earlyLink F M (carriers F B M) b) (x : Child a b) :
    noParent (carriers F B M) a := by
  intro c mc y
  have z : c ≠ b := fun h => noCycle p.valid (mx ma).1 (mx mb).1 x (h ▸ y)
  have ac : a ≠ c := fun h => irreflexive p.valid (mx ma).1 (h.symm ▸ y)
  have ab : a ≠ b := fun h => irreflexive p.valid (mx ma).1 (h.symm ▸ x)
  have d : (b,c) ∈ edges (carriers F B M) := by
    rcases memberEdge mb mc (Ne.symm z) with t|t
    · exact t
    have q := edgeRight (List.Pairwise.filter _ (chronology p.valid.ok.1 p.valid.fr)) t
    have h : ∀ L : List Gate, L.Pairwise (fun i j => i ≠ j ∧ ¬ Child i j) →
        (c,b) ∈ edges L → a ∈ L → False := by
      intro L
      induction L with
      | nil => simp
      | cons j L ih =>
        intro v i m
        obtain ⟨k,l⟩ := List.pairwise_cons.mp v
        rcases List.mem_append.mp i with s|s
        · obtain ⟨t,mq,r⟩ := List.mem_map.mp s
          simp only [Prod.mk.injEq] at r
          obtain ⟨rfl,rfl⟩ := r
          exact (k _ ((List.mem_cons.mp m).resolve_left ac)).2 y
        rcases List.mem_cons.mp m with rfl|m
        · exact (k _ (edgeIn s).2).2 x
        exact ih l s m
    exact False.elim (h _ (List.Pairwise.filter _ (chronology p.valid.ok.1 p.valid.fr)) t ma)
  have i : Linked F M c a := ⟨u _ mc _ ma,.inl y⟩
  have j : Linked F M a b := ⟨u _ ma _ mb,.inl x⟩
  obtain ⟨s,ms,t,mt,n,k,l⟩ := fewChild p mc ma mb (Ne.symm ac) z ab i (e _ d).flip j
  simp only [List.forall_mem_cons] at k l
  simp at ms mt
  grind

theorem firstUnique (p : Reduced F)
    (u : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (i : earlyLink F M (carriers F B M) b) (j : earlyLink F M (carriers F B M) c)
    (x : Child a b) (y : Child a c) : b = c := by
  apply Classical.byContradiction;intro z
  have ac : a ≠ c := fun h => irreflexive p.valid (mx ma).1 (h.symm ▸ y)
  have ab : a ≠ b := fun h => irreflexive p.valid (mx ma).1 (h.symm ▸ x)
  have l : Linked F M b c := (memberEdge mb mc z).elim (i _) (fun h => (j _ h).flip)
  obtain ⟨s,ms,t,mt,n,k,r⟩ := fewChild p ma mb mc ab ac z
    ⟨u _ ma _ mb,.inl x⟩ ⟨u _ ma _ mc,.inl y⟩ l
  simp only [List.forall_mem_cons] at k r
  simp at ms mt
  grind
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
