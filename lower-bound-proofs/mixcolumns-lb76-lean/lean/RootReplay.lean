import ExactProjection
import QuietWitness
import Centres

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Centres MC.Sharing MC.Reverse
open Triple (quiet)
open Seventh (incoming)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {F G H : List Gate} {k x y : Mask} {g : Gate}

/-- All already available signals with this restricted value. -/
def bucket (F : List Gate) (k : Mask) := (wires F).filter (fun x => key x == k)

/-- Each group can use its first two attachments for free. Count later
attachments, including duplicate occurrences if any. -/
def lateEntries : List Gate → Nat
  | [] => 0
  | g::F => lateEntries F + if incoming g ∧ 3 ≤ (bucket F (key (val g))).length then 1 else 0

/-- Traverse newest to oldest. A nonzero key becomes relevant when a
    cancellation at that key can use an earlier value. -/
def requests (g : Gate) (D : Word) :=
  if quiet (val g) then key g.1 :: D else D

def debt : List Gate → Word → Nat
  | [], _ => 0
  | g::F, D => debt F (requests g D) +
      if key (val g) ∈ D ∧ incoming g ∧ 3 ≤ (bucket F (key (val g))).length then 1 else 0

/-- A second charged occurrence matters only if its key is later
    cancelled. Recomputing a mask already on a wire is harmless. -/
def safe : List Gate → Word → Prop
  | [], _ => True
  | g::F, D => safe F (requests g D) ∧
      (charged g → key (val g) ∈ D → bucket F (key (val g)) = [] ∨ val g ∈ wires F)

variable {D : Word}

private structure Replay (D : Word) (F G : List Gate) : Prop where
  wf : wellFormed G
  zero : ∀ x ∈ wires F, key x = 0 → Has G x
  nonzero : ∀ k ∈ D, k ≠ 0 → Centred G (bucket F k)

private theorem bucketMem : x ∈ bucket F k ↔ x ∈ wires F ∧ key x = k := by
  simp [bucket]

private theorem consOther (h : key (val g) ≠ k) : bucket (g::F) k = bucket F k := by
  change ((val g)::wires F).filter (fun x => key x == k) = _
  simp [h,bucket]

private theorem consSame : bucket (g::F) (key (val g)) = val g :: bucket F (key (val g)) := by
  change ((val g)::wires F).filter (fun x => key x == key (val g)) = _
  simp [bucket]

private theorem origin (w : wellFormed F) (m : x ∈ wires F) (q : ¬quiet x) :
    key x ∈ (base F).map key := by
  revert q
  apply ancestors w (P:=fun y => ¬quiet y → key y ∈ (base F).map key) _ _ m
  · intro y j _ h
    exact List.mem_map_of_mem (List.mem_append_right _
      (List.mem_filter.mpr ⟨j,by simp [h]⟩))
  intro g j a b n
  by_cases i : incoming g
  · have vis : key (val g) ≠ 0 := fun e => n ((keyZero _).mpr e)
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp i).2 with l|r
    · have k : key (val g) = key g.2 := by
        rw [val,keyAdd,(keyZero _).mp l];bv_decide
      rw [k]
      exact b (fun t => vis (k.trans ((keyZero _).mp t)))
    have k : key (val g) = key g.1 := by
      rw [val,keyAdd,(keyZero _).mp r];bv_decide
    rw [k]
    exact a (fun t => vis (k.trans ((keyZero _).mp t)))
  exact List.mem_map_of_mem (List.mem_append_left _
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨j,by simp [n,i]⟩)))

private theorem start (D : Word) : Replay D [] [] := by
  refine ⟨rfl,fun _ j _ => .inr j,?_⟩
  intro k _ n x m
  refine ⟨x,m,?_⟩
  intro y r
  obtain ⟨a,b⟩ := bucketMem.mp m
  obtain ⟨c,d⟩ := bucketMem.mp r
  have check : inputs.all (fun u => inputs.all (fun v =>
      decide (key u ≠ 0 → key u = key v → u = v))) := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check x a) y c)
    (by rw [b];exact n) (b.trans d.symm)
  left;bv_decide

private theorem quietStep (r : Replay (key g.1 :: D) F G) (a : g.1 ∈ wires F) (b : g.2 ∈ wires F)
    (q : key (val g) = 0) : ∃ H, Replay D (g::F) H ∧ H.length ≤ G.length + 1 := by
  have eq : key g.1 = key g.2 := by rw [val,keyAdd] at q;bv_decide
  have step0 : ∃ H, wellFormed H ∧ H.length ≤ G.length + 1 ∧ Extends G H ∧ Has H (val g) := by
    by_cases n : key g.1 = 0
    · exact step r.wf (r.zero _ a n) (r.zero _ b (eq.symm.trans n))
    have s : g.1 ∈ bucket F (key g.1) := bucketMem.mpr ⟨a,rfl⟩
    obtain ⟨c,_,t⟩ := r.nonzero _ List.mem_cons_self n _ s
    obtain ⟨H,w,l,e,j⟩ := step r.wf (t _ s) (t _ (bucketMem.mpr ⟨b,eq.symm⟩))
    rw [show g.1 ^^^ c ^^^ (g.2 ^^^ c) = val g by unfold val;bv_decide] at j
    exact ⟨H,w,l,e,j⟩
  obtain ⟨H,w,l,e,j⟩ := step0
  refine ⟨H,⟨w,?_,?_⟩,l⟩
  · intro x m h
    rcases List.mem_cons.mp m with rfl|v
    · exact j
    exact e _ (r.zero _ v h)
  intro k mk n
  rw [consOther (by rw [q];exact Ne.symm n)]
  exact (r.nonzero k (List.mem_cons_of_mem _ mk) n).weaken e

private theorem visibleStep (r : Replay D F G) (w : wellFormed H) (e : Extends G H)
    (n : key (val g) ≠ 0) (s : key (val g) ∈ D → Centred H (val g :: bucket F (key (val g)))) : Replay D (g::F) H := by
  refine ⟨w,?_,?_⟩
  · intro x m h
    rcases List.mem_cons.mp m with rfl|v
    · contradiction
    exact e _ (r.zero _ v h)
  intro k m t
  by_cases j : key (val g) = k
  · subst k;rw [consSame]; exact s m
  rw [consOther j]
  exact (r.nonzero k m t).weaken e

private theorem enterStep (r : Replay D F G) (a : g.1 ∈ wires F) (b : g.2 ∈ wires F)
    (n : key (val g) ≠ 0) (i : incoming g) (m : key (val g) ∈ D) :
    ∃ H, Replay D (g::F) H ∧ H.length ≤ G.length +
      (if 3 ≤ (bucket F (key (val g))).length then 1 else 0) := by
  have p : ∃ x ∈ bucket F (key (val g)), Has G (val g ^^^ x) := by
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp i).2 with l|h
    · have z := (keyZero _).mp l
      refine ⟨g.2,bucketMem.mpr ⟨b,by rw [val,keyAdd,z];bv_decide⟩,?_⟩
      rw [show val g ^^^ g.2 = g.1 by unfold val;bv_decide];exact r.zero _ a z
    have z := (keyZero _).mp h
    refine ⟨g.1,bucketMem.mpr ⟨a,by rw [val,keyAdd,z];bv_decide⟩,?_⟩
    rw [show val g ^^^ g.1 = g.2 by unfold val;bv_decide];exact r.zero _ b z
  obtain ⟨x,mem,d⟩ := p
  obtain ⟨H,w,l,e,s⟩ := attach r.wf (r.nonzero _ m n) mem d
  exact ⟨H,visibleStep r w e n (fun _ => s),l⟩

private theorem over_cons (g : Gate) (F : List Gate) :
    over (g::F) = (if charged g ∧ key (val g) ∈ (base F).map key then 1 else 0) + over F := by
  unfold charged
  by_cases h : (!quiet (val g) && !incoming g) = true
  · simp only [over,base,List.filter_cons,h,if_true,List.map_cons,List.cons_append,excess,true_and]
  simp [over,base,h]

private theorem visible_cons (g : Gate) (F : List Gate) :
    visible (g::F) = visible F + if quiet (val g) then 0 else 1 := by
  cases h : quiet (val g) <;> simp [visible,h]

theorem noRootRepeat (w : wellFormed F) (h : over F = 0) (D : Word) : safe F D := by
  induction F generalizing D with
  | nil => trivial
  | cons g F ih =>
    rw [over_cons] at h
    have t := (wf_cons.mp w).2
    refine ⟨ih t (by omega) _,?_⟩
    intro cg _
    left
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y my
    obtain ⟨u,k⟩ := bucketMem.mp my
    have q : ¬quiet (val g) := by
      have := (Bool.and_eq_true_iff.mp cg).1
      simpa using this
    have j := origin t u (fun z => q ((keyZero _).mpr (k.symm.trans ((keyZero _).mp z))))
    rw [k] at j
    rw [if_pos ⟨cg,j⟩] at h;omega

theorem debtLe (F : List Gate) (D : Word) : debt F D ≤ lateEntries F := by
  induction F generalizing D with
  | nil => exact Nat.le_refl _
  | cons g F ih =>
    have := ih (requests g D)
    rw [debt,lateEntries]
    by_cases j : key (val g) ∈ D
    · simp only [j,true_and];omega
    simp [j];omega

private theorem construct (w : wellFormed F) (h : safe F D) :
    ∃ G, Replay D F G ∧ G.length + visible F ≤ F.length + debt F D := by
  induction F generalizing D with
  | nil => exact ⟨[],start D,by simp [debt,visible]⟩
  | cons g F ih =>
    obtain ⟨⟨a,b⟩,t⟩ := wf_cons.mp w
    rw [safe] at h
    obtain ⟨G,r,l⟩ := ih t h.1
    rw [List.length_cons,visible_cons,debt]
    by_cases q : quiet (val g)
    · simp only [requests,q,if_true] at r l ⊢
      obtain ⟨H,d,j⟩ := quietStep r a b ((keyZero _).mp q)
      exact ⟨H,d,by omega⟩
    have n : key (val g) ≠ 0 := fun z => q ((keyZero _).mpr z)
    simp only [requests,q,Bool.false_eq_true,if_false] at r l ⊢
    by_cases m : key (val g) ∈ D
    · by_cases i : incoming g
      · obtain ⟨H,d,j⟩ := enterStep r a b n i m
        exact ⟨H,d,by simp only [m,i,true_and];omega⟩
      refine ⟨G,visibleStep r r.wf (MC.Centres.refl G) n ?_,by omega⟩
      intro _
      rcases h.2 (by simp [charged,q,i]) m with e|e
      · rw [e];exact MC.Centres.singleton _ _
      have mem : val g ∈ bucket F (key (val g)) := bucketMem.mpr ⟨e,rfl⟩
      obtain ⟨c,v,f⟩ := r.nonzero _ m n _ mem
      intro _ _
      refine ⟨c,List.mem_cons_of_mem _ v,?_⟩
      intro y j
      rcases List.mem_cons.mp j with rfl|k
      · exact f _ mem
      exact f _ k
    exact ⟨G,visibleStep r r.wf (MC.Centres.refl G) n (fun j => False.elim (m j)),by omega⟩

/-- For the twelve outputs on stripes 2, 5 and 6, produce a standalone
    circuit from the submitted schedule, with a certified gate count. -/
theorem replayQuiet (ok : Computes F) (h : safe F []) :
    ∃ G, wellFormed G ∧ QuietMap.targets ⊆ wires G ∧
      G.length + visible F ≤ F.length + debt F [] := by
  obtain ⟨G,r,l⟩ := construct ok.1 h
  refine ⟨G,r.wf,?_,l⟩
  intro x m
  have d : QuietMap.targets.all (fun x => outputs.contains x && decide (x ≠ 0 ∧ key x = 0)) := by
    decide +kernel
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp d x m)
  obtain ⟨n,j⟩ := of_decide_eq_true b
  exact (r.zero _ (ok.2 _ (List.contains_iff_mem.mp a)) j).resolve_left n

theorem replayPrice (ok : Computes F) (h : safe F []) :
    34 + visible F ≤ F.length + debt F [] := by
  obtain ⟨G,w,t,l⟩ := replayQuiet ok h
  have := QuietMap.lower34 w t
  omega

theorem strongPrice82 (ok : Computes F) (h : safe F []) :
    82 + over F ≤ F.length + debt F [] := by
  have := replayPrice ok h
  have := visible48 ok
  omega

theorem price82 (ok : Computes F) (h : over F = 0) :
    82 ≤ F.length + lateEntries F := by
  have := strongPrice82 ok (noRootRepeat ok.1 h [])
  have := debtLe F []
  omega

theorem necessarySharing (ok : Computes F) (l : F.length ≤ 76) :
    0 < over F ∨ 6 ≤ lateEntries F := by
  by_cases h : over F = 0
  · have := price82 ok h;omega
  exact .inl (by omega)

theorem necessaryExits (ok : Computes F) (l : F.length ≤ 76) :
    ¬safe F [] ∨ 6 + over F ≤ debt F [] := by
  by_cases h : safe F []
  · have := strongPrice82 ok h;omega
  exact .inl h

#print axioms necessaryExits
end MC.Cut.Strip.Fold.Triad.Exterior
