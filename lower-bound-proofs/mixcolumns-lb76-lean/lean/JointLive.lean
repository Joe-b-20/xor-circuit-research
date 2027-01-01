import JointRead
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
def pending (F : List Gate) (T : List (Nib × Mask)) :=
  ∀ x ∈ primary (col 2), x ∈ F.map val → x ∈ T.map Prod.snd

theorem pendingStart (F : List Gate) : pending F startQ := by
  intro x m _
  exact (show primary (col 2) ⊆ startQ.map Prod.snd by decide) m

theorem pendingSkip (h : pending (g::F) T) : pending F T := by
  intro x m u
  exact h x m (List.mem_cons_of_mem _ u)

theorem pendingRest (h : pending (g::F) T) (fr : Fresh (g::F)) :
    pending F (rest (val g) T) := by
  intro x m u
  have ne : x ≠ val g := fun e => fr.1 (e ▸ tailVal u)
  obtain ⟨a,d,e⟩ := List.mem_map.mp (pendingSkip h x m u)
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨d,bne_iff_ne.mpr (by rw [e];exact ne)⟩,e⟩

theorem pendingPull (h : pending (g::F) T) (fr : Fresh (g::F)) : pending F (pull g T) := by
  intro x m u
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (pendingRest h fr x m u))

theorem pendingEnter (h : pending (g::F) T) (W : List (Nib × Mask)) :
    pending F (joinQ g T W) := by
  intro x m u
  have w := pendingSkip h x m u
  unfold joinQ;split
  · exact List.mem_cons_of_mem _ w
  exact w

def readyQ (F : List Gate) (T : List (Nib × Mask)) :=
  ∀ a ∈ T, Triple.quiet a.2 ∧ (a.2 ∈ wires F ∨ a.2 &&& TwoHoles.in12 = 0)

theorem readyStart (p : Valid F) : readyQ F startQ := by
  intro a m
  have k : a.2 ∈ primary (col 2) :=
    (show startQ.map Prod.snd ⊆ primary (col 2) by decide) (List.mem_map_of_mem m)
  have q : (primary (col 2)).all Triple.quiet := by native_decide
  exact ⟨List.all_eq_true.mp q _ k,.inl (p.ok.2 _ ((show primary (col 2) ⊆ outputs by decide) k))⟩

theorem readyRest (h : readyQ (g::F) T) : readyQ F (rest (val g) T) := by
  intro a m
  obtain ⟨u,n⟩ := List.mem_filter.mp m
  obtain ⟨q,w⟩ := h _ u
  exact ⟨q,w.imp_left (fun k => (List.mem_cons.mp k).resolve_left (bne_iff_ne.mp n))⟩

theorem readySkip (h : readyQ (g::F) T)
    (v : val g ∉ T.map Prod.snd ∨ ¬Triple.quiet (val g) ∨ val g &&& TwoHoles.in12 = 0) :
    readyQ F T := by
  intro a m
  obtain ⟨q,w⟩ := h _ m
  refine ⟨q,?_⟩
  rcases w with k|k
  · rcases List.mem_cons.mp k with e|n
    · rw [e] at q ⊢
      exact .inr ((v.resolve_left (fun f => f (List.mem_map.mpr ⟨a,m,e⟩))).resolve_left
        (fun y => y q))
    exact .inl n
  exact .inr k

theorem readyPull (h : readyQ (g::F) T) (wf : wellFormed (g::F))
    (a : Triple.quiet g.1) (b : Triple.quiet g.2) : readyQ F (pull g T) := by
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨a,.inl (wf_cons.mp wf).1.1⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨b,.inl (wf_cons.mp wf).1.2⟩
  exact readyRest h _ m

theorem readyEnter (h : readyQ (g::F) T) (wf : wellFormed (g::F))
    (j : Seventh.incoming g) (W : List (Nib × Mask)) : readyQ F (joinQ g T W) := by
  obtain ⟨v,a⟩ := Bool.and_eq_true_iff.mp j
  have n : ¬Triple.quiet (val g) := fun m => by simp [m] at v
  have w := readySkip h (.inr (.inl n))
  unfold joinQ;split
  · intro y m
    rcases List.mem_cons.mp m with rfl|m
    · have e : Triple.quiet (edge g) ∧ edge g ∈ wires F := by
        unfold edge;split
        next q => exact ⟨q,(wf_cons.mp wf).1.1⟩
        next q => exact ⟨(Bool.or_eq_true_iff.mp a).resolve_left q,(wf_cons.mp wf).1.2⟩
      exact ⟨e.1,.inl e.2⟩
    exact w _ m
  exact w

end MC.Cut.Strip.Fold.Triad.Exterior
