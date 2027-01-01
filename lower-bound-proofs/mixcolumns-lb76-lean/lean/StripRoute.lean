import StripMeasure
import StripForward
import CutLocal
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
variable {F G T : List Gate} {U : Word} {tag : Gate → Mask} {g : Gate} {i j : Nat} {x : Mask}

/-- A path in the actual program, ignoring the parity of the paths. -/
inductive Leads (F : List Gate) (x : Mask) : Mask → Prop where
  | here : Leads F x x
  | via {y : Mask} {g : Gate} : Leads F x y → g ∈ F → (y = g.1 ∨ y = g.2) → Leads F x (val g)

def Confined (F : List Gate) (j : Nat) (v : Mask) :=
  ∀ x ∈ inputs, Leads F x v → x ∈ seed (project j) false

theorem ancestors (wf : wellFormed F) {P : Mask → Prop} (atRoot : ∀ y ∈ inputs, Leads F y x → P y)
    (step : ∀ h ∈ F, P h.1 → P h.2 → P (val h)) (m : x ∈ wires F) : P x := by
  suffices ∀ G : List Gate, G ⊆ F → wellFormed G → ∀ z ∈ wires G,
      (∀ y ∈ inputs, Leads F y z → P y) → P z from
    this F (List.Subset.refl _) wf _ m atRoot
  intro G
  induction G with
  | nil => exact fun _ _ _ a b => b _ a .here
  | cons h G ih =>
    intro s w z u a
    obtain ⟨e,l⟩ := List.cons_subset.mp s
    obtain ⟨⟨b,c⟩,d⟩ := wf_cons.mp w
    rcases List.mem_cons.mp u with rfl|r
    · exact step h e (ih l d _ b (fun _ v t => a _ v (.via t e (.inl rfl))))
        (ih l d _ c (fun _ v t => a _ v (.via t e (.inr rfl))))
    exact ih l d _ r a

def common (i j : Nat) (x : Mask) :=
  (seed (project i) false).contains x && (seed (project j) false).contains x

theorem geometry : ∀ i ∈ positions, ∀ j ∈ positions, i < j →
    ((positions.any fun k => inputs.all fun x => !common i j x || (x &&& stripe k) == x) ||
    (dropHigh j && inputs.all fun x => !common i j x || (x &&& paidMask j) == 0)) = true := by
  native_decide

/-- Among the surviving copies of any gate, at most one can have
all its input ancestors in the ordinary input set of that position. -/
theorem confinedPair (w : wellFormed F) (r : Fresh F) (m : x ∈ wires F)
    (s : i ∈ positions) (t : j ∈ positions) (lt : i < j)
    (a : Confined F i x) (b : Confined F j x) : x ∈ box (stage F) j F := by
  have both (y) (u : y ∈ inputs) (v : Leads F y x) : common i j y :=
    Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (a _ u v),List.contains_iff_mem.mpr (b _ u v)⟩
  rcases Bool.or_eq_true_iff.mp (geometry _ s _ t lt) with l|d
  · obtain ⟨k,o,e⟩ := List.any_eq_true.mp l
    have q : x ∈ stage F ∧ x &&& stripe k = x := by
      apply ancestors (P:=fun y => y ∈ stage F ∧ y &&& stripe k = y) w _ _ m
      · intro y u v
        have h := List.all_eq_true.mp e _ u
        rw [both _ u v,Bool.not_true,Bool.false_or] at h
        exact ⟨(stageInfo r).1 u,beq_iff_eq.mp h⟩
      intro g u h p
      have z : val g &&& stripe k = val g := by
        have y := h.2;have v := p.2
        unfold val;bv_decide
      exact ⟨keepAll u h.1 p.1 (laneOf o z) w r,z⟩
    exact (boxInfo _ _ _).1 q.1
  obtain ⟨l,e⟩ := Bool.and_eq_true_iff.mp d
  have q : x ∈ box (stage F) j F ∧ x &&& paidMask j = 0 := by
    apply ancestors (P:=fun y => y ∈ box (stage F) j F ∧ y &&& paidMask j = 0) w _ _ m
    · intro y u v
      have h := List.all_eq_true.mp e _ u
      rw [both _ u v,Bool.not_true,Bool.false_or] at h
      exact ⟨(boxInfo _ _ _).1 ((stageInfo r).1 u),beq_iff_eq.mp h⟩
    intro g u h p
    have z : val g &&& paidMask j = 0 := by
      have y := h.2;have v := p.2
      unfold val;bv_decide
    exact ⟨acceptAll u h.1 p.1 l z w r,z⟩
  exact q.1

/-- A path from an irrelevant input to a live wire contains a wire
whose marked uses cancel completely at this same output position. -/
theorem onPath (p : Forward F U) (eq : U = F.map tag)
    {y : Mask} (u : x ∈ inputs) (n : x ∉ seed (project j) false) (l : Leads F x y)
    (v : (project j).lit (vector (supply false F tag) y)) :
    ∃ z ∈ missing (project j) false F tag, Leads F x z ∧ Leads F z y := by
  induction l with
  | here => exact (n (seedOf _ false p.fr tag u v)).elim
  | @via z g q m d ih =>
    rw [gatePort _ p.fr tag m] at v
    by_cases a : (project j).lit (vector (supply false F tag) z)
    · obtain ⟨h,s,b,c⟩ := ih a
      exact ⟨h,s,b,.via c m d⟩
    have k : z ∈ tickets (project j) (demand false F tag) := by
      refine List.mem_map.mpr ⟨(z,tag g),List.mem_filter.mpr ⟨List.mem_append.mpr
        (.inl (List.mem_flatMap.mpr ⟨g,m,?_⟩)),v⟩,rfl⟩
      rcases d with rfl|rfl <;> simp
    have mem : z ∈ wires F := by
      apply allWires p.ok.1 m
      rcases d with rfl|rfl <;> simp [eqn]
    rw [flowEq p eq] at a
    exact ⟨z,List.mem_filter.mpr ⟨mem,Bool.and_eq_true_iff.mpr
      ⟨by rw [Bool.eq_false_iff.mpr a];rfl,List.contains_iff_mem.mpr k⟩⟩,q,.via .here m d⟩
end MC.Cut.Strip
