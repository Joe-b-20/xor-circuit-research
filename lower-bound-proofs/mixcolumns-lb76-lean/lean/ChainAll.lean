import ChainLocal
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask}

/-- A nonlocal XOR of two stage values can only project to zero or to
    an existing stage wire. -/
theorem lostRoot (p : Valid F) (w : Window B M)
    (a : g.1 ∈ stage F) (d : g.2 ∈ stage F) (u : val g &&& M ≠ val g) :
    val g &&& M ∈ 0 :: stage F := by
  rw [show val g &&& M = (g.1 &&& M) ^^^ (g.2 &&& M) by unfold val;bv_decide]
  rcases stageProject p w (List.mem_cons_of_mem _ a) with l|l <;>
    rcases stageProject p w (List.mem_cons_of_mem _ d) with r|r <;> rw [l,r]
  · simp
  · simp [d]
  · simp [a]
  exact (u (by unfold val;bv_decide)).elim

/-- Locality of the terminal value of a two-gate chain forces locality
    of both shared values. -/
theorem chainFromTop (p : Least F) (b : bridges F B ≤ 2) (w : Window B M)
    (m : g ∈ F) (c : across F whole B g) (n : ¬(g.1 ∈ stage F ∧ g.2 ∈ stage F))
    (top : val g &&& M = val g) :
    ∀ j ∈ F, across F whole B j → val j &&& M = val j := by
  obtain ⟨h,_,_,_,a,d,⟨s,t,v⟩,cover⟩ := chainTwo p b m c n
  intro j l r
  rcases cover j l r with e|e
  · rw [e];exact top
  rw [e]
  have parent : val h = val g ^^^ s := by
    unfold val at *
    rcases v with v|v <;> bv_decide
  apply Classical.byContradiction; intro bad
  rcases stageProject p.valid w (List.mem_cons_of_mem _ t) with f|f
  · have u := lostRoot p.valid w a d bad
    rw [show val h &&& M = val g by bv_decide] at u
    exact (List.mem_cons.mp u).elim (acrossNonzero p.valid c) (acrossIff.mp c).1
  exact bad (by bv_decide)

theorem chainAllLocal (p : Least F) (b : bridges F B ≤ 2) (w : Window B M)
    (m : g ∈ F) (c : across F whole B g) (n : ¬(g.1 ∈ stage F ∧ g.2 ∈ stage F))
    (no : ∀ y, port F B y → y ∈ 0 :: stage F → y &&& M = y) :
    ∀ j ∈ F, across F whole B j → val j &&& M = val j :=
  chainFromTop p b w m c n (chainTopLocal p b w m c n no)
#print axioms chainAllLocal
end
end MC.Cut.Strip.Fold.Triad.Core
