import PairedRebuild
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Parallel
open MC.Innovations (sums)
open Spill
variable {M N : Mask} {I : Word}

/-- The label is the XOR difference of the two views. It records each
    disputed coordinate once, regardless of which side kept the bit. -/
def diff (M N x : Mask) := (x &&& M) ^^^ (x &&& N)
def visible (M N x : Mask) := x &&& M ≠ 0 ∧ x &&& N ≠ 0
def support (F : List Gate) (B : Nat → Bool) (M N : Mask) :=
  F.filter fun g => across F whole B g && decide (visible M N (val g) ∧ diff M N (val g) ≠ 0)
def joint (M N : Mask) (g : Gate) := diff M N (val g)
def readyBoth (M N : Mask) (g : Gate) := decide (visible M N g.1 ∧ visible M N g.2)
def entry (F : List Gate) (B : Nat → Bool) (M N : Mask) :=
  (support F B M N).filter fun g => !readyBoth M N g

theorem linear (M N x y : Mask) :
    diff M N (x ^^^ y) = diff M N x ^^^ diff M N y := by unfold diff;bv_decide

theorem value (M : Mask) (g : Gate) : val (shift M g) = val g &&& M := by
  unfold val shift;bv_decide

theorem stageAgreement (p : Valid F) (w : Window B M) (z : Window (complement B) N)
    (s : x ∈ stage F) (v : visible M N x) : diff M N x = 0 := by
  have a := (stageProject p w (List.mem_cons_of_mem _ s)).resolve_left v.1
  have b := (stageProject p z (List.mem_cons_of_mem _ s)).resolve_left v.2
  simp [diff,a,b]

theorem sideInfo (a : double F B M N g) :
    across F whole B g ∧ visible M N g.1 ∧ visible M N g.2 ∧ visible M N (val g) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨k,t⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨n,u⟩ := of_decide_eq_true i
  have h := (of_decide_eq_true k).2
  obtain ⟨x1,y1,v⟩ := of_decide_eq_true j
  obtain ⟨x2,y2,d⟩ := of_decide_eq_true t
  exact ⟨acrossIff.mpr ⟨n,u,h⟩,⟨x1,x2⟩,⟨y1,y2⟩,fun e => v (List.mem_cons.mpr (.inl e)),
    fun e => d (List.mem_cons.mpr (.inl e))⟩

theorem supportInfo (v : g ∈ support F B M N) :
    g ∈ F ∧ across F whole B g ∧ visible M N (val g) ∧ diff M N (val g) ≠ 0 := by
  obtain ⟨i,j⟩ := List.mem_filter.mp v
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp j
  exact ⟨i,a,of_decide_eq_true b⟩

theorem supported (m : g ∈ F) (c : across F whole B g) (v : visible M N (val g))
    (d : diff M N (val g) ≠ 0) : g ∈ support F B M N :=
  List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨c,decide_eq_true ⟨v,d⟩⟩⟩

theorem jointSpan (p : Valid F) (w : Window B M) (z : Window (complement B) N) :
    sums ((support F B M N).map (joint M N)) ⊆ sums ((entry F B M N).map (joint M N)) := by
  let S := sums ((entry F B M N).map (joint M N))
  have zero : (0 : Mask) ∈ S := Innovations.zero _
  let P := fun x : Mask => reaches F B x → reaches F (complement B) x →
    visible M N x → diff M N x ∈ S
  have root (x) (i : x ∈ inputs) : P x := by
    intro _ _ u
    rw [stageAgreement p w z ((stageInfo p.fr).1 i) u]
    exact zero
  have step (g) (m : g ∈ F) (l : P g.1) (r : P g.2) : P (val g) := by
    intro h k a
    by_cases t : diff M N (val g) = 0
    · rw [t];exact zero
    by_cases b : readyBoth M N g
    · obtain ⟨x,y⟩ := of_decide_eq_true b
      have d := follow m h
      have e := follow m k
      rw [val,linear]
      exact Innovations.add (l d.1 e.1 x) (r d.2 e.2 y)
    have c := acrossIff.mpr ⟨fun s => t (stageAgreement p w z s a),h,k⟩
    have q : g ∈ entry F B M N := List.mem_filter.mpr ⟨supported m c a t,by simp [b]⟩
    exact MC.Reverse.memberSum (List.mem_map_of_mem (f:=joint M N) q)
  apply Innovations.included
  intro x m
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,c,u,_⟩ := supportInfo h
  have d := acrossIff.mp c
  have k : val g ∈ wires F := List.mem_append.mpr (.inl (List.mem_map_of_mem t))
  exact ancestors (P:=P) p.ok.1 (fun y i _ => root y i) step k d.2.1 d.2.2 u

theorem doubleSupport (F : List Gate) (B : Nat → Bool) (M N : Mask) :
    F.filter (differing F B M N byValue) ⊆ (support F B M N).filter (readyBoth M N) := by
  intro g h
  obtain ⟨m,a⟩ := List.mem_filter.mp h
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨r,i,j,k⟩ := sideInfo b
  have d : diff M N (val g) ≠ 0 := by
    have v : val g &&& M ≠ val g &&& N := by simpa [byValue,value] using c
    unfold diff;bv_decide
  exact List.mem_filter.mpr ⟨supported m r k d,decide_eq_true ⟨i,j⟩⟩

theorem jointRank (p : Valid F) (w : Window B M) (z : Window (complement B) N)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((support F B M N).map (joint M N))) :
    I.length + V F B M N ≤ (support F B M N).length := by
  have h := subLen nd (Innovations.included (s.trans (jointSpan p w z)))
  rw [Innovations.sumsize,Innovations.sumsize,Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    entry,List.length_map] at h
  have b := subLen ((gatesND p.fr).filter _) (doubleSupport F B M N)
  have j := (List.filter_append_perm (readyBoth M N) (support F B M N)).length_eq
  rw [List.length_append] at j
  unfold V;omega

theorem rankRebuild (p : Valid F) (w : Window B M) (z : Window (complement B) N)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((support F B M N).map (joint M N))) :
    ∃ G, Computes G ∧ Fresh G ∧ G.length + D F B M N + I.length ≤
      F.length + (support F B M N).length := by
  obtain ⟨G,c,t,h⟩ := reconstruct p w z
  have := jointRank p w z nd s
  exact ⟨G,c,t,by omega⟩
end Parallel
end
end MC.Cut.Strip.Fold.Triad.Core
