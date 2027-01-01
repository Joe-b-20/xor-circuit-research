import Complete95

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {P : Bundle.Plan} {r : Nat}

/-- All carried values for the second run have already been made by the
first run, or belong to the common stage. -/
private theorem upperSupply (P : Bundle.Plan) (h : dropHigh (r+1)) :
    Bundle.supply P (r+1) ⊆ (P.run r).map val ++ (0 :: stage P.root) := by
  intro x m
  rcases Bundle.prevStock P h m with rfl|a
  · exact List.mem_append_right _ List.mem_cons_self
  change x ∈ (P.run r).map val ++ stage P.root at a
  exact List.mem_append.mpr ((List.mem_append.mp a).imp_right
    (fun u => List.mem_cons_of_mem _ u))

/-- In a paired block the second program goes first in the list, because
a gate reads wires from the suffix that follows it. -/
theorem packBlock (v : Bundle.Valid P) (s : r ∈ blocks) :
    ∃ L : List Gate, containsAll (0 :: stage P.root) L ∧
      (∀ i ∈ positions, block i = r → primary (col i) ⊆ L.map val ++ (0 :: stage P.root)) ∧
      L.length = amountIn r (Bundle.size P) := by
  have low : r ∈ positions ∧ ¬dropHigh r :=
    (show ∀ r ∈ blocks, r ∈ positions ∧ ¬dropHigh r by decide) _ s
  obtain ⟨wf,out⟩ := Bundle.simpleRun v low.1 low.2
  have members (i) (si : i ∈ positions) (eq : block i = r) :
      i = r ∨ (r = 0 ∨ r = 3) ∧ i = r+1 :=
    (show ∀ i ∈ positions, ∀ r ∈ blocks, block i = r →
      i = r ∨ (r = 0 ∨ r = 3) ∧ i = r+1 by decide) _ si _ s eq
  by_cases pair : r = 0 ∨ r = 3
  · have up : r+1 ∈ positions ∧ dropHigh (r+1) := by
      rcases pair with rfl|rfl <;> decide
    have cover := upperSupply P up.2
    refine ⟨P.run (r+1) ++ P.run r,Portals.appendRuns wf
      (Bundle.monoRun (v.ready _ up.1) cover),?_,?_⟩
    · intro i si eq x m
      rw [List.map_append,List.append_assoc]
      rcases members _ si eq with e|⟨_,e⟩
      · subst i;exact List.mem_append_right _ (out m)
      subst i
      exact List.mem_append.mpr ((List.mem_append.mp (v.out _ up.1 m)).imp_right
        (fun u => cover u))
    rw [List.length_append,pairAmount pair]
    exact Nat.add_comm _ _
  have single : r ∈ Ripple.singles := by
    simp [blocks] at s;simp [Ripple.singles];omega
  refine ⟨P.run r,wf,?_,by rw [Ripple.soloAmount single];rfl⟩
  intro i si eq
  have e := (members _ si eq).resolve_right (fun u => pair u.1)
  exact e.symm ▸ out

/-- Concatenating independent block programs preserves every primary
output in the selected blocks and adds their exact lengths. -/
private theorem packList (v : Bundle.Valid P) (rs : List Nat) (h : rs ⊆ blocks) :
    ∃ L : List Gate, containsAll (0 :: stage P.root) L ∧
      (∀ i ∈ positions, block i ∈ rs → primary (col i) ⊆ L.map val ++ (0 :: stage P.root)) ∧
      L.length = (rs.map (fun r => amountIn r (Bundle.size P))).sum := by
  induction rs with
  | nil => exact ⟨[],True.intro,by simp,rfl⟩
  | cons r rs ih =>
    obtain ⟨first,tail⟩ := List.cons_subset.mp h
    obtain ⟨M,wm,om,lm⟩ := packBlock v first
    obtain ⟨N,wn,on',ln⟩ := ih tail
    refine ⟨M ++ N,Portals.appendRuns wn (Bundle.monoRun wm
      (fun _ u => List.mem_append_right _ u)),?_,?_⟩
    · intro i si selected x m
      rw [List.map_append,List.append_assoc]
      rcases List.mem_cons.mp selected with e|e
      · exact List.mem_append.mpr ((List.mem_append.mp (om _ si e m)).imp_right
          (fun y => List.mem_append_right _ y))
      exact List.mem_append_right _ (on' _ si e m)
    rw [List.length_append,lm,ln,List.map_cons,List.sum_cons]

theorem packBlocks (v : Bundle.Valid P) (B : Nat → Bool) :
    ∃ L : List Gate, containsAll (0 :: stage P.root) L ∧
      (∀ i ∈ positions, B (block i) → primary (col i) ⊆ L.map val ++ (0 :: stage P.root)) ∧
      L.length = ((blocks.filter B).map (fun r => amountIn r (Bundle.size P))).sum := by
  obtain ⟨L,w,o,n⟩ := packList v (blocks.filter B) (fun _ m => (List.mem_filter.mp m).1)
  exact ⟨L,w,fun i si selected => o _ si (List.mem_filter.mpr ⟨blockMem si,selected⟩),n⟩

end MC.Cut.Strip.Fold.Triad.Core
