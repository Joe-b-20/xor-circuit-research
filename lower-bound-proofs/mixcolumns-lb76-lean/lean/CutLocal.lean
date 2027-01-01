import CutWitness
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
variable {F G T : List Gate} {U I : Word} {tag : Gate → Mask} {g : Gate} {i j : Nat}

theorem keepAll (m : g ∈ F) (a : g.1 ∈ stage F) (b : g.2 ∈ stage F)
    (v : singleLane (val g)) (w : wellFormed F) (r : Fresh F) : val g ∈ stage F := by
  induction F with
  | nil => contradiction
  | cons h F ih =>
    obtain ⟨⟨l,u⟩,s⟩ := wf_cons.mp w
    have old : ∀ x ∈ wires F, x ∈ stage (h::F) → x ∈ stage F := by
      intro x t o
      rw [stage] at o;split at o
      · exact (List.mem_cons.mp o).resolve_left (fun e => r.1 (e ▸ t))
      exact o
    rcases List.mem_cons.mp m with eq|q
    · subst h
      have c : keepGate (stage F) g := Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨v,List.contains_iff_mem.mpr (old _ l a)⟩,
          List.contains_iff_mem.mpr (old _ u b)⟩
      rw [stage,if_pos c];exact List.mem_cons_self
    have z := allWires s q
    have e := ih q (old _ (z (by simp [eqn] : g.1 ∈ eqn g)) a)
      (old _ (z (by simp [eqn] : g.2 ∈ eqn g)) b) s r.2
    rw [stage];split
    · exact List.mem_cons_of_mem _ e
    exact e

theorem laneOf {x : Mask} (u : i ∈ positions) (h : x &&& stripe i = x) : singleLane x := by
  apply List.all_eq_true.mpr
  intro j v
  by_cases e : i = j
  · subst j;exact Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr h))
  have z := (show ∀ a ∈ positions, ∀ b ∈ positions, a ≠ b → stripe a &&& stripe b = 0 by
    native_decide) i u j v e
  have m : x &&& stripe j = 0 := by
    calc
      _ = x &&& stripe i &&& stripe j := by rw [h]
      _ = 0 := by rw [BitVec.and_assoc,z];simp
  have n : nib j x = 0 := by
    have a := List.mem_range.mp v
    have cases8 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    unfold nib stripe at *
    rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_decide
  exact Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr n))

theorem contained (w : wellFormed F) (r : Fresh F) (u : i ∈ positions)
    (wf : containsAll I G) (sub : G ⊆ F) (raw : I ⊆ inputs) (h : ∀ x ∈ I, x &&& stripe i = x) :
    G.map val ++ I ⊆ stage F := by
  induction G with
  | nil => exact raw.trans (stageInfo r).1
  | cons g G ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp sub
    have m := localMask wf _ h (val g) List.mem_cons_self
    obtain ⟨l,v,q⟩ := wf
    have t := ih q b
    exact List.cons_subset.mpr ⟨keepAll a (t l) (t v) (laneOf u m) w r,t⟩

def paired (i j : Nat) : Test := fun z => (project i).lit z && (project j).lit z
def rect (i j : Nat) : Bool := [(0,1),(1,0),(3,4),(4,3)].contains (i,j)
theorem commons : ∀ i ∈ positions, ∀ j ∈ positions, i ≠ j → ¬rect i j →
    positions.any fun k => (starts false (paired i j)).all fun x => (x &&& stripe k) == x := by
  native_decide
theorem pairRule (p : Duality false F T U) (eq : U = F.map tag) (n : lostCount false F tag = 0)
    (m : g ∈ F) (o : val g ∉ stage F) (a : i ∈ positions) (b : j ∈ positions) (d : i ≠ j)
    (v : (project i).lit (tag g)) (w : (project j).lit (tag g)) : rect i j := by
  apply Classical.byContradiction;intro u
  obtain ⟨k,t,y⟩ := List.any_eq_true.mp (commons _ a _ b d u)
  have gr : Growing (paired i j) := by
    intro z f l h
    obtain ⟨e,r⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨l i (List.mem_range.mp a) e,l j (List.mem_range.mp b) r⟩
  have run := wideRun p eq gr
  rw [show canceled false F tag = [] from List.eq_nil_of_length_eq_zero
    (by rw [canceledLength,n]),List.append_nil] at run
  have raw : starts false (paired i j) ⊆ inputs := by
    rw [← (endpoints false).2.2.1];exact (List.filter_sublist.map Prod.fst).subset
  have l := contained p.ok.1 p.fr t run List.filter_sublist.subset raw
    (fun _ m => beq_iff_eq.mp (List.all_eq_true.mp y _ m))
  exact o (l (List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨g,List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨v,w⟩⟩,rfl⟩))))
#print axioms MC.Cut.pairRule
end MC.Cut
