import SupplyResult88
namespace MC.Cut.Strip.Closure
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Zones (insideZone)
set_option maxHeartbeats 6500000
set_option maxRecDepth 17000
variable {G F : List Gate} {V S : Word} {P : Gate → Prop} {g : Gate}

def unrestricted (_g : Gate) : Prop := True
def localGate (g : Gate) : Prop :=
  ∀ i ∈ positions, insideZone i (val g) → insideZone i g.1 ∧ insideZone i g.2

/-- S is an obstruction inside the available set V. Every alternative
allowed recipe for an element of S depends on at least one element of S. -/
def Block (P : Gate → Prop) (V S : Word) :=
  S ⊆ V ∧ (∃ x ∈ outputs, x ∈ S) ∧ (∀ x ∈ inputs, x ∉ S) ∧
  ∀ a ∈ V, ∀ b ∈ V, a ^^^ b ∈ S → P (a,b) → a ∈ S ∨ b ∈ S

def realizes (P : Gate → Prop) (V : Word) :=
  ∃ G, Computes G ∧ Fresh G ∧ wires G ⊆ V ∧ ∀ g ∈ G, P g

theorem size (v : wires G ⊆ V) (f : Fresh G) : G.length + 32 ≤ V.length := by
  have y := subLen (wiresND f) v
  rwa [wires,List.length_append,List.length_map,show inputs.length = 32 by rfl] at y

theorem missing (s : Block P V S) (v : wires G ⊆ V) (w : wellFormed G)
    (k : ∀ g ∈ G, P g) : ∀ x ∈ wires G, x ∉ S := by
  induction G with
  | nil => exact s.2.2.1
  | cons g F ih =>
    have z : wires F ⊆ V := fun _ m => v (by rw [wires_cons];exact List.mem_cons_of_mem _ m)
    obtain ⟨⟨l,r⟩,q⟩ := wf_cons.mp w
    obtain ⟨p,t⟩ := List.forall_mem_cons.mp k
    have a := ih z q t
    intro x m u
    rw [wires_cons] at m
    rcases List.mem_cons.mp m with rfl|h
    · exact (s.2.2.2 _ (z l) _ (z r) u p).elim (a _ l) (a _ r)
    exact a _ h u

theorem obstruction (s : Block P V S) (h : realizes P V) : False := by
  obtain ⟨G,w,_,v,k⟩ := h
  obtain ⟨x,m,e⟩ := s.2.1
  exact missing s v w.1 k x (w.2 _ m) e

/-- Repeatedly add any available legal gate until no more can be added. -/
theorem saturate {F : List Gate} (P : Gate → Prop) (v : wires F ⊆ V) (w : wellFormed F) (f : Fresh F)
    (k : ∀ g ∈ F, P g) :
    ∃ G, wellFormed G ∧ Fresh G ∧ wires G ⊆ V ∧ (∀ g ∈ G, P g) ∧
      ∀ a ∈ wires G, ∀ b ∈ wires G, a ^^^ b ∈ V → P (a,b) → a ^^^ b ∈ wires G := by
  by_cases h : ∀ a ∈ wires F, ∀ b ∈ wires F, a ^^^ b ∈ V → P (a,b) → a ^^^ b ∈ wires F
  · exact ⟨F,w,f,v,k,h⟩
  obtain ⟨a,q⟩ := Classical.not_forall.mp h
  obtain ⟨la,q⟩ := Classical.not_imp.mp q
  obtain ⟨b,q⟩ := Classical.not_forall.mp q
  obtain ⟨lb,q⟩ := Classical.not_imp.mp q
  obtain ⟨u,q⟩ := Classical.not_imp.mp q
  obtain ⟨t,d⟩ := Classical.not_imp.mp q
  have v' : wires ((a,b)::F) ⊆ V := by rw [wires_cons];exact List.cons_subset.mpr ⟨u,v⟩
  exact saturate (F:=(a,b)::F) P v' (wf_cons.mpr ⟨⟨la,lb⟩,w⟩) ⟨d,f⟩ (List.forall_mem_cons.mpr ⟨t,k⟩)
termination_by V.length - F.length
decreasing_by have := size v f;rw [List.length_cons];omega

theorem alternative (P : Gate → Prop) (i : inputs ⊆ V) (o : outputs ⊆ V) :
    realizes P V ↔ ¬∃ S, Block P V S := by
  constructor
  · rintro h ⟨S,s⟩;exact obstruction s h
  intro h
  obtain ⟨G,w,f,v,k,r⟩ := saturate (F:=[]) P i rfl True.intro (by simp)
  refine ⟨G,⟨w,?_⟩,f,v,k⟩
  intro x m
  apply Classical.byContradiction;intro d
  let S := V.filter fun y => !(wires G).contains y
  have mem (x) : x ∈ S ↔ x ∈ V ∧ x ∉ wires G := by simp [S]
  apply h
  refine ⟨S,fun _ m => ((mem _).mp m).1,⟨x,m,(mem _).mpr ⟨o m,d⟩⟩,?_,?_⟩
  · intro y q b;exact ((mem _).mp b).2 (List.mem_append.mpr (.inr q))
  intro a va b vb m p
  obtain ⟨z,n⟩ := (mem _).mp m
  by_cases a1 : a ∈ wires G
  · by_cases b1 : b ∈ wires G
    · exact (n (r _ a1 _ b1 z p)).elim
    exact .inr ((mem _).mpr ⟨vb,b1⟩)
  exact .inl ((mem _).mpr ⟨va,a1⟩)

theorem maskBound (h : realizes localGate V) : 120 ≤ V.length := by
  obtain ⟨G,w,f,v,k⟩ := h
  have := Routes.closed88 w k
  have := size v f
  omega

/-- This quantifies over arbitrary extra masks, with no fixed ordering,
and all possible parent pairs in the enlarged set. -/
theorem everyRepair (h : Computes F) (E : Word) (n : F.length + E.length ≤ 87) :
    ∃ S, Block localGate (wires F ++ E) S := by
  have i : inputs ⊆ wires F ++ E :=
    fun _ m => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m)))
  have o : outputs ⊆ wires F ++ E := fun _ m => List.mem_append.mpr (.inl (h.2 _ m))
  apply Classical.byContradiction;intro b
  have v := maskBound ((alternative localGate i o).mpr b)
  rw [List.length_append,wires,List.length_append,List.length_map,show inputs.length = 32 by rfl] at v
  omega

theorem signalCriterion : MC.Optimal88 ↔
    ∀ V : Word, inputs ⊆ V → outputs ⊆ V → V.length ≤ 119 →
      (∃ S, Block localGate V S) → ∃ T, Block unrestricted V T := by
  constructor
  · intro p V i o n _
    apply Classical.byContradiction;intro b
    obtain ⟨G,h,f,v,_⟩ := (alternative unrestricted i o).mpr b
    have := size v f;have := p.2 G h;omega
  intro p
  refine ⟨MC.upper88,fun F h => Nat.le_of_not_gt fun n => ?_⟩
  have i : inputs ⊆ wires F := fun _ m => List.mem_append.mpr (.inr m)
  have o : outputs ⊆ wires F := fun _ m => h.2 _ m
  have l : (wires F).length ≤ 119 := by
    rw [wires,List.length_append,List.length_map,show inputs.length = 32 by rfl];omega
  have b := everyRepair h [] (by simp;omega)
  rw [List.append_nil] at b
  obtain ⟨T,t⟩ := p _ i o l b
  obtain ⟨G,s,w,f,v⟩ := reduce h.1
  have u : wires G ⊆ wires F := by
    intro x m
    rcases List.mem_append.mp m with a|a
    · exact List.mem_append.mpr (.inl ((s.map val).subset a))
    exact List.mem_append.mpr (.inr a)
  exact obstruction t ⟨G,⟨w,fun _ m => v (h.2 _ m)⟩,f,u,fun _ _ => True.intro⟩
#print axioms alternative
#print axioms maskBound
#print axioms everyRepair
#print axioms signalCriterion
end MC.Cut.Strip.Closure
