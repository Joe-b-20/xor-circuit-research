import SupplyClosure
namespace MC.Cut.Strip.Closure
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Zones (insideZone footprint)
set_option maxHeartbeats 7500000
set_option maxRecDepth 16000
variable {F G : List Gate} {V S : Word} {g : Gate}

def inZone (x : Mask) := positions.any fun i => insideZone i x
def usable (V : Word) := V.filter inZone
def waste (V : Word) := (V.filter (fun x => !(inZone x))).length

theorem known : inputs.all inZone ∧ outputs.all inZone := by native_decide

theorem trimmed (i : inputs ⊆ V) (o : outputs ⊆ V) (n : (usable V).length ≤ 119) :
    ∃ S, Block localGate V S ∧ S ⊆ usable V := by
  have i1 : inputs ⊆ usable V := fun _ m => List.mem_filter.mpr ⟨i m,List.all_eq_true.mp known.1 _ m⟩
  have o1 : outputs ⊆ usable V := fun _ m => List.mem_filter.mpr ⟨o m,List.all_eq_true.mp known.2 _ m⟩
  have s : ∃ S, Block localGate (usable V) S := by
    apply Classical.byContradiction;intro h
    have := maskBound ((alternative localGate i1 o1).mpr h);omega
  obtain ⟨S,a,b,d,r⟩ := s
  refine ⟨S,⟨fun _ m => (List.mem_filter.mp (a m)).1,b,d,?_⟩,a⟩
  intro x u y v m k
  obtain ⟨j,f,h⟩ := List.any_eq_true.mp (List.mem_filter.mp (a m)).2
  obtain ⟨l,q⟩ := k j f h
  exact r _ (List.mem_filter.mpr ⟨u,List.any_eq_true.mpr ⟨j,f,l⟩⟩)
    _ (List.mem_filter.mpr ⟨v,List.any_eq_true.mpr ⟨j,f,q⟩⟩) m k

theorem count (V : Word) : (usable V).length + waste V = V.length := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    unfold usable waste at *
    cases t : inZone x <;> simp only [List.filter_cons,t,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

theorem repair88 (h : Computes F) (E : Word) (n : F.length + E.length ≤ 87 + waste (wires F)) :
    ∃ S, Block localGate (wires F ++ E) S ∧ S ⊆ usable (wires F ++ E) := by
  refine trimmed (fun _ m => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr m))))
    (fun _ m => List.mem_append.mpr (.inl (h.2 _ m))) ?_
  have t := count (wires F)
  have a : (wires F).length = F.length + 32 := by
    rw [wires,List.length_append,List.length_map];rfl
  rw [usable,List.filter_append,List.length_append]
  unfold usable at t
  have := List.length_filter_le inZone E
  omega

theorem firstCross (s : Block localGate V S) (w : wellFormed G) (v : wires G ⊆ V)
    (q : ∃ x ∈ wires G, x ∈ S) :
    ∃ g ∈ G, val g ∈ S ∧ g.1 ∉ S ∧ g.2 ∉ S ∧ ¬localGate g := by
  induction G with
  | nil =>
    obtain ⟨x,m,t⟩ := q
    exact (s.2.2.1 x m t).elim
  | cons g G ih =>
    have sub : wires G ⊆ V := fun _ m => v (by rw [wires_cons];exact List.mem_cons_of_mem _ m)
    obtain ⟨⟨a,b⟩,f⟩ := wf_cons.mp w
    by_cases z : ∃ x ∈ wires G, x ∈ S
    · obtain ⟨x,m,t⟩ := ih f sub z
      exact ⟨x,List.mem_cons_of_mem _ m,t⟩
    have r (x) (m : x ∈ wires G) : x ∉ S := fun u => z ⟨_,m,u⟩
    obtain ⟨x,m,t⟩ := q
    rw [wires_cons] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨g,List.mem_cons_self,t,r _ a,r _ b,
        fun k => (s.2.2.2 _ (sub a) _ (sub b) t k).elim (r _ a) (r _ b)⟩
    exact (r _ m t).elim

theorem outside (h : ¬localGate g) :
    ∃ i ∈ positions, insideZone i (val g) ∧
      (g.1 &&& ~~~(footprint i)) = (g.2 &&& ~~~(footprint i)) ∧
      (g.1 &&& ~~~(footprint i)) ≠ 0 := by
  obtain ⟨i,t⟩ := Classical.not_forall.mp h
  obtain ⟨v,t⟩ := Classical.not_imp.mp t
  obtain ⟨y,z⟩ := Classical.not_imp.mp t
  refine ⟨i,v,y,?_⟩
  simp only [insideZone,beq_iff_eq,val] at y z
  bv_decide

/-- One set S works against all rewiring and order changes, including
programs with repeated values and arbitrary extra gates on these masks. -/
theorem unavoidable (h : Computes F) (E : Word) (n : F.length + E.length ≤ 87 + waste (wires F)) :
    ∃ S, Block localGate (wires F ++ E) S ∧
      ∀ G, Computes G → wires G ⊆ wires F ++ E →
        ∃ g ∈ G, val g ∈ S ∧ g.1 ∉ S ∧ g.2 ∉ S ∧
          ∃ i ∈ positions, insideZone i (val g) ∧
            (g.1 &&& ~~~(footprint i)) = (g.2 &&& ~~~(footprint i)) ∧
            (g.1 &&& ~~~(footprint i)) ≠ 0 := by
  obtain ⟨S,s,_⟩ := repair88 h E n
  refine ⟨S,s,?_⟩
  intro G k v
  obtain ⟨x,m,t⟩ := s.2.1
  obtain ⟨g,y,u,a,b,r⟩ := firstCross s k.1 v ⟨x,k.2 _ m,t⟩
  exact ⟨g,y,u,a,b,outside r⟩

theorem localW : ∀ g ∈ witness, localGate g := by
  have e := Zones.witnessLedger.2.2.2.2.2
  intro g m i v h
  have q := List.all_eq_true.mp (List.all_eq_true.mp e g m) i v
  simpa only [h,Bool.not_true,Bool.false_or,Bool.and_eq_true] using q

theorem rewired : Zones.growth.length = 91 ∧ (Zones.rebuild Zones.growth outputs).length = 92 ∧
    wires witness ⊆ wires Zones.growth ∧ realizes localGate (wires Zones.growth) ∧
    ¬∃ S, Block localGate (wires Zones.growth) S := by
  have t : (wires witness).all (wires Zones.growth).contains := by native_decide
  have s : wires witness ⊆ wires Zones.growth :=
    fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp t _ m)
  have r : realizes localGate (wires Zones.growth) :=
    ⟨witness,correct88,Routes.validWitness.fr,s,localW⟩
  exact ⟨Zones.increases.2.2.1,Zones.increases.2.2.2.2.2,s,r,fun ⟨_,b⟩ => obstruction b r⟩

theorem exact120 : (∀ V, realizes localGate V → 120 ≤ (usable V).length) ∧
    realizes localGate (wires witness) ∧ (usable (wires witness)).length = 120 := by
  refine ⟨?_,⟨witness,correct88,Routes.validWitness.fr,List.Subset.refl _,localW⟩,by native_decide⟩
  intro V r
  obtain ⟨G,w,f,v,k⟩ := r
  apply Nat.le_of_not_gt;intro h
  obtain ⟨_,b,_⟩ := trimmed (V:=V) (fun _ m => v (List.mem_append.mpr (.inr m)))
    (fun _ m => v (w.2 _ m)) (by omega)
  exact obstruction b ⟨G,w,f,v,k⟩
#print axioms unavoidable
#print axioms rewired
#print axioms exact120
end MC.Cut.Strip.Closure
