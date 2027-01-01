import PathConflict
import EarlyBase
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Core.Trim TwoHoles

theorem earlierHit (j : Nat) (k : Nib) (x : Mask) (T : List (Nib × Mask))
    (h : ∀ a ∈ T, a.1 &&& k ≠ 0 → stamp F a.2 < j)
    (n : hit x T &&& k ≠ 0) : stamp F x < j := by
  induction T with
  | nil => simp [hit,observe] at n
  | cons a t ih =>
    obtain ⟨s,y⟩ := a
    change ((if y == x then s else 0) ^^^ hit x t) &&& k ≠ 0 at n
    by_cases b : hit x t &&& k ≠ 0
    · exact ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) b
    by_cases e : y = x
    · subst y
      have q : s &&& k ≠ 0 := by rw [if_pos (beq_self_eq_true _)] at n;bv_decide
      exact h _ List.mem_cons_self q
    rw [if_neg (fun d => e (beq_iff_eq.mp d)),zeros] at n
    contradiction

theorem beforeEdge (j : Nat) (k : Nib) (a : stamp F y < stamp F x)
    (h : ∀ b ∈ T, b.1 &&& k ≠ 0 → stamp F b.2 < j) :
    hit x T &&& k ≠ 0 → stamp F y < j :=
  fun n => Nat.lt_trans a (earlierHit _ _ _ _ h n)

theorem earlyStep (p : Valid F) (g : Gate) (m : g ∈ F) (S : List (Nib × Mask))
    (h : early F S) :
    early F (moved (val g) (tail g) S) ∧ ∀ X, early F X → early F ((hit (val g) S,edge g)::X) := by
  have e := stampEarly p.ok.1 p.fr m
  have f (y : Mask) (a : stamp F y < stamp F (val g)) (X : List (Nib × Mask)) (u : early F X) :
      early F ((hit (val g) S,y)::X) := by
    intro b r
    rcases List.mem_cons.mp r with rfl|t
    · exact ⟨beforeEdge _ _ a (fun _ v => (h _ v).1),
        beforeEdge _ _ a (fun _ v => (h _ v).2.1),
        beforeEdge _ _ a (fun _ v => (h _ v).2.2.1),
        beforeEdge _ _ a (fun _ v => (h _ v).2.2.2)⟩
    exact u _ t
  refine ⟨?_,f _ (by unfold edge;split;exact e.1;exact e.2)⟩
  have t : early F (rest (val g) S) := fun _ w => h _ (List.mem_filter.mp w).1
  unfold moved;split
  · exact t
  exact f _ (by unfold tail;split;exact e.2;exact e.1) _ t

theorem timedPaths (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (n : (roots F).Nodup) :
    ∃ L U, L.map Prod.snd = labels F ∧ subsum L 1 = row 2 ∧ subsum L 2 = row 10 ∧
      subsum L 4 = row 18 ∧ subsum L 8 = row 26 ∧ U.length ≤ 5 ∧ known L U ∧ early F L := by
  obtain ⟨a,ma,ea⟩ := List.mem_map.mp (out (show row 2 ∈ primary (col 2) by decide))
  obtain ⟨b,mb,eb⟩ := List.mem_map.mp (out (show row 10 ∈ primary (col 2) by decide))
  obtain ⟨c,mc,ec⟩ := List.mem_map.mp (out (show row 18 ∈ primary (col 2) by decide))
  obtain ⟨d,md,ed⟩ := List.mem_map.mp (out (show row 26 ∈ primary (col 2) by decide))
  have pair : ∀ g ∈ [a,b,c,d], g.1 ∈ wires F ∧ g.2 ∈ wires F ∧ quiet g.1 ≠ true ∧ quiet g.2 ≠ true ∧ key g.1 = key g.2 := by
    intro g e
    apply fromExit p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl <;> assumption
  have time (g : Gate) (m : g ∈ exits2 F) {x} (e : val g = x) :
      stamp F g.1 < stamp F x ∧ stamp F g.2 < stamp F x :=
    e ▸ stampEarly p.ok.1 p.fr (List.mem_filter.mp m).1
  have init : early F (tickets a b c d) := by
    have A := time a ma ea
    have B := time b mb eb
    have C := time c mc ec
    have D := time d md ed
    intro i v
    simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

    · exact ⟨fun _ => A.1,fun bad => (bad (show (1 : Nib) &&& 2 = 0 by decide)).elim,fun bad => (bad (show (1 : Nib) &&& 4 = 0 by decide)).elim,fun bad => (bad (show (1 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun _ => A.2,fun bad => (bad (show (1 : Nib) &&& 2 = 0 by decide)).elim,fun bad => (bad (show (1 : Nib) &&& 4 = 0 by decide)).elim,fun bad => (bad (show (1 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (2 : Nib) &&& 1 = 0 by decide)).elim,fun _ => B.1,fun bad => (bad (show (2 : Nib) &&& 4 = 0 by decide)).elim,fun bad => (bad (show (2 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (2 : Nib) &&& 1 = 0 by decide)).elim,fun _ => B.2,fun bad => (bad (show (2 : Nib) &&& 4 = 0 by decide)).elim,fun bad => (bad (show (2 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (4 : Nib) &&& 1 = 0 by decide)).elim,fun bad => (bad (show (4 : Nib) &&& 2 = 0 by decide)).elim,fun _ => C.1,fun bad => (bad (show (4 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (4 : Nib) &&& 1 = 0 by decide)).elim,fun bad => (bad (show (4 : Nib) &&& 2 = 0 by decide)).elim,fun _ => C.2,fun bad => (bad (show (4 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (8 : Nib) &&& 1 = 0 by decide)).elim,fun bad => (bad (show (8 : Nib) &&& 2 = 0 by decide)).elim,fun bad => (bad (show (8 : Nib) &&& 4 = 0 by decide)).elim,fun _ => D.1⟩
    · exact ⟨fun bad => (bad (show (8 : Nib) &&& 1 = 0 by decide)).elim,fun bad => (bad (show (8 : Nib) &&& 2 = 0 by decide)).elim,fun bad => (bad (show (8 : Nib) &&& 4 = 0 by decide)).elim,fun _ => D.2⟩
  obtain ⟨L,U,eq,aa,bb,cc,dd,len,ad,j⟩ :=
    fiveWith (P:=early F) (a:=a) (b:=b) (c:=c) (d:=d) p.ok.1 n pair init
      (fun _ m => (List.not_mem_nil m).elim) (earlyStep p)
  exact ⟨L,U,eq,aa.trans ea,bb.trans eb,cc.trans ec,dd.trans ed,len,ad,j⟩
end MC.Cut.Strip.Fold.Triad.Exterior
