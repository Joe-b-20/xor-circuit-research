import OneGain
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

/-- Either ordering of the same two operands. -/
def EitherGate (g : Gate) (x y : Mask) :=
  (g.1 = x ∧ g.2 = y) ∨ (g.1 = y ∧ g.2 = x)

structure Reduced (F : List Gate) : Prop extends Least F where
  noTriangle : ∀ a ∈ F, ∀ b ∈ F, ∀ g ∈ F, ∀ u v t,
    EitherGate a u t → EitherGate b v t → EitherGate g (val a) (val b) → False
  noUndo : ∀ a ∈ F, ∀ b ∈ F, ∀ g ∈ F, ∀ u v t,
    EitherGate a u t → EitherGate b (val a) v → EitherGate g (val b) t → False

namespace Trim

/-- A source of g is an operand or a predecessor of an operand. -/
def source (F : List Gate) (g : Gate) (x : Mask) := Leads F x g.1 ∨ Leads F x g.2

def Compatible (F : List Gate) (q : Gate → Gate) :=
  (∀ g, val (q g) = val g) ∧
  ∀ g ∈ F, source F g (q g).1 ∧ source F g (q g).2

variable {q : Gate → Gate} {I : Word}

theorem followPath (l : Leads F x y) (r : Leads F y z) : Leads F x z := by
  induction r with
  | here => exact l
  | via _ h e ih => exact .via ih h e

theorem sourceRead (l : Leads F x y) (r : source F g y) (m : g ∈ F) : Leads F x (val g) := by
  rcases r with a|a
  · exact .via (followPath l a) m (.inl rfl)
  exact .via (followPath l a) m (.inr rfl)

theorem oldPath (w : Compatible F q) (l : Leads (F.map q) x y) : Leads F x y := by
  induction l with
  | here => exact .here
  | @via y k _ m d ih =>
    obtain ⟨g,t,rfl⟩ := List.mem_map.mp m
    rw [w.1]
    apply sourceRead ih _ t
    rcases d with a|a
    · rw [a];exact (w.2 g t).1
    rw [a];exact (w.2 g t).2

theorem oldWires (w : Compatible F q) (L : List Gate) : wires (L.map q) = wires L := by
  induction L with
  | nil => rfl
  | cons g L ih => rw [List.map_cons,wires_cons,wires_cons,ih,w.1]

theorem impossibleInput (fr : Fresh F) (m : g ∈ F) : val g ∉ inputs := by
  induction F with
  | nil => contradiction
  | cons h F ih =>
    rcases List.mem_cons.mp m with rfl|s
    · exact fun v => fr.1 (List.mem_append.mpr (.inr v))
    exact ih fr.2 s

theorem liftSeal (fr : Fresh F) (l : L ⊆ F) (v : I ⊆ wires L) (closed : Sealed I L) :
    Sealed I F := by
  intro g m s
  obtain ⟨h,t,e⟩ := List.mem_map.mp ((List.mem_append.mp (v s)).resolve_right (impossibleInput fr m))
  have a := sameGate fr m (l t) e
  subst h
  exact closed g t s

theorem sealLead (s : Sealed I F) (l : Leads F x y) (t : y ∈ I) : x ∈ I := by
  induction l with
  | here => exact t
  | @via y g _ m a ih =>
    have b := s g m t
    apply ih
    exact a.elim (fun h => h.symm ▸ b.1) (fun h => h.symm ▸ b.2)

theorem compatibleInputs (w : Compatible F q) (m : g ∈ F) (s : Sealed I F)
    (l : g.1 ∈ I) (r : g.2 ∈ I) : (q g).1 ∈ I ∧ (q g).2 ∈ I := by
  have a (x) (b : source F g x) : x ∈ I :=
    b.elim (fun h => sealLead s h l) (fun h => sealLead s h r)
  exact ⟨a _ (w.2 g m).1,a _ (w.2 g m).2⟩

theorem compatRun (p : Valid F) (w : Compatible F q) (l : L ⊆ F) (wf : wellFormed L)
    (fr : Fresh L) :
    wellFormed (L.map q) ∧ Fresh (L.map q) ∧ stage L ⊆ stage (L.map q) := by
  induction L with
  | nil => exact ⟨rfl,trivial,List.Subset.refl _⟩
  | cons g L ih =>
    obtain ⟨m,b⟩ := List.cons_subset.mp l
    obtain ⟨⟨a,d⟩,t⟩ := wf_cons.mp wf
    obtain ⟨v,h,z⟩ := ih b t fr.2
    have closed : Sealed (wires L) F :=
      liftSeal p.fr b (List.Subset.refl _) (by
        intro k u _
        exact ⟨allWires t u (by simp [eqn] : k.1 ∈ eqn k),
          allWires t u (by simp [eqn] : k.2 ∈ eqn k)⟩)
    have r := compatibleInputs w m closed a d
    rw [List.map_cons]
    have ok : wellFormed (q g :: L.map q) := wf_cons.mpr ⟨by rw [oldWires w];exact r,v⟩
    have fresh : Fresh (q g :: L.map q) := ⟨by rw [oldWires w,w.1];exact fr.1,h⟩
    refine ⟨ok,fresh,?_⟩
    have prev : stage (L.map q) ⊆ stage (q g :: L.map q) := by
      rw [stage];split
      · exact fun _ x => List.mem_cons_of_mem _ x
      exact List.Subset.refl _
    rw [stage]
    split
    next u =>
      obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp u
      obtain ⟨o,k⟩ := Bool.and_eq_true_iff.mp c
      have sealedStage := liftSeal p.fr b (stageInfo fr.2).2.1 (stageInfo fr.2).2.2.2.1
      obtain ⟨u1,u2⟩ := compatibleInputs w m sealedStage (List.contains_iff_mem.mp k)
        (List.contains_iff_mem.mp e)
      exact List.cons_subset.mpr ⟨by
        rw [←w.1 g]
        exact keepAll List.mem_cons_self (prev (z u1)) (prev (z u2)) (by rw [w.1];exact o) ok fresh,
        z.trans prev⟩
    exact z.trans prev

theorem compatValid (p : Valid F) (w : Compatible F q) :
    Valid (F.map q) ∧ stage F ⊆ stage (F.map q) := by
  obtain ⟨v,f,z⟩ := compatRun p w (List.Subset.refl _) p.ok.1 p.fr
  exact ⟨⟨⟨v,by rw [oldWires w];exact p.ok.2⟩,f⟩,z⟩

end Trim
end
end MC.Cut.Strip.Fold.Triad.Core
