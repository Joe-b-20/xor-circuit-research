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

private theorem firstInGroup (p : Valid F) (sub : L ⊆ F) (nd : L.Nodup) (k : 3 ≤ L.length) :
    ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ j ∈ L, ¬ Child j a) ∧
      (∀ j ∈ L, j ≠ a → ¬ Child j b) ∧
      (∀ j ∈ L, j ≠ a → j ≠ b → ¬ Child j c) := by
  let H := F.filter (fun g => decide (g ∈ L))
  have memH (j : Gate) : j ∈ L ↔ j ∈ H := by
    constructor
    · intro i;exact List.mem_filter.mpr ⟨sub i,decide_eq_true i⟩
    exact fun v => of_decide_eq_true (List.mem_filter.mp v).2
  have n0 := subLen (ys:=H) nd (fun j x => (memH j).mp x)
  have q : H.reverse.Pairwise (fun a b => b ≠ a ∧ ¬Child b a) :=
    List.pairwise_reverse.mpr (List.Pairwise.filter _ (chronology p.ok.1 p.fr))
  have n : 3 ≤ H.reverse.length := by rw [List.length_reverse];omega
  match h : H.reverse with
  | [] | [_] | [_,_] => simp [h] at n
  | a::b::c::R =>
    rw [h] at q
    obtain ⟨A,T⟩ := List.pairwise_cons.mp q
    obtain ⟨B',T⟩ := List.pairwise_cons.mp T
    have C := (List.pairwise_cons.mp T).1
    have mem (j) : j ∈ L ↔ j ∈ a::b::c::R := by
      rw [←h,List.mem_reverse];exact memH j
    have ma := (mem a).mpr (by simp)
    have mb := (mem b).mpr (by simp)
    have mc := (mem c).mpr (by simp)
    refine ⟨a,ma,b,mb,c,mc,Ne.symm (A b (by simp)).1,Ne.symm (A c (by simp)).1,
      Ne.symm (B' c (by simp)).1,?_,?_,?_⟩
    · intro j m
      rcases List.mem_cons.mp ((mem j).mp m) with rfl|l
      · exact irreflexive p (sub ma)
      exact (A _ l).2
    · intro j m u
      have l := (List.mem_cons.mp ((mem j).mp m)).resolve_left u
      rcases List.mem_cons.mp l with rfl|s
      · exact irreflexive p (sub mb)
      exact (B' _ s).2
    intro j m u v
    have l := (List.mem_cons.mp ((mem j).mp m)).resolve_left u
    have e := (List.mem_cons.mp l).resolve_left v
    rcases List.mem_cons.mp e with rfl|s
    · exact irreflexive p (sub mc)
    exact (C _ s).2

theorem twoRoots (p : Reduced F) (sub : L ⊆ carriers F B M) (n : 3 ≤ L.length)
    (nd : L.Nodup) (link : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Linked F M x y) :
    ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ (∀ x ∈ L, ¬ Child x u) ∧ (∀ x ∈ L, ¬ Child x v) := by
  obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc,ra,rb,rc⟩ :=
    firstInGroup p.valid (fun _ m => (mx (sub m)).1) nd n
  obtain ⟨u,i,v,j,h,d,e⟩ := fewChild p (sub ma) (sub mb) (sub mc) ab ac bc
    (link _ ma _ mb ab) (link _ ma _ mc ac) (link _ mb _ mc bc)
  have rise (k : Gate) (m : k ∈ [a,b,c]) (r : ∀ x ∈ [a,b,c], ¬ Child x k) :
      ∀ x ∈ L, ¬ Child x k := by
    intro x t
    by_cases y : x ∈ [a,b,c]
    · exact r _ y
    simp at m y
    rcases m with rfl|rfl|rfl
    · exact ra _ t
    · exact rb _ t y.1
    exact rc _ t y.1 y.2.1
  have s : [a,b,c] ⊆ L := by simp [ma,mb,mc]
  exact ⟨u,s i,v,s j,h,rise _ i d,rise _ j e⟩

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
