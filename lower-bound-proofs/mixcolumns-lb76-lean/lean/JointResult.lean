import JointSplit
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {tag : Gate → Mask} {g : Gate} {x : Mask} {i j : Nat}
def pair01 (F : List Gate) (tag : Gate → Mask) :=
  margin F 0 + spare0 F tag + surplus F tag 0 + surplus F tag 1
def pair34 (F : List Gate) (tag : Gate → Mask) :=
  margin F 3 + spare3 F tag + surplus F tag 3 + surplus F tag 4

theorem first (p : Forward F (F.map tag)) (n : ¬Crosses F tag) : 1 ≤ pair01 F tag := by
  by_cases t : surplus F tag 1 = 0
  · obtain ⟨_,b,c⟩ := poolFacts p.fr
    have i := counted p.ok.1 p.fr c b (goalsIn p n) (mustPay p t)
    have a := firstBudget p n
    have y := (margins p.fr).2.1
    rw [pair01,surplus,show billAt 0 = 14 by decide]
    omega
  unfold pair01;omega

theorem second (p : Forward F (F.map tag)) (c : ¬Obstruction34 F tag) : 1 ≤ pair34 F tag := by
  unfold pair34
  by_cases z : spare3 F tag = 0
  · by_cases t : surplus F tag 4 = 0
    · have a := eleven3 p c z t
      have b := three p (quiet3 c)
      have d := combined3 p (quiet3 c)
      have y := (margins p.fr).2.2
      rw [surplus,show billAt 3 = 17 by decide]
      omega
    omega
  omega

theorem separateCosts (r : Fresh F) (tag : Gate → Mask) :
    pair01 F tag + pair34 F tag ≤ overhead F tag := by
  have y := (margins r).1
  have b := splitSpare F tag
  unfold pair01 pair34 overhead
  rw [show positions = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem clean85 (h : Computes F) (fr : Fresh F) (r : Record F (originKey false) (F.map tag))
    (n : lostCount false F tag = 0) : 85 ≤ F.length := by
  have p : Forward F (F.map tag) := ⟨asRun h,fr,r⟩
  have c := clearOf n
  have a := first p (noCross p c)
  have b := second p (clear34 c)
  have d := separateCosts fr tag
  have t := (clean h fr r n).2
  omega

def Obstruction (F : List Gate) (tag : Gate → Mask) :=
  ∃ j ∈ dirty F tag, j ≠ 1 ∧ ∃ g ∈ F, onSite j (tag g) ∧
    ∃ x ∈ inputs, ((j = 0 ∧ x &&& stripe 1 ≠ 0) ∨ (2 ≤ j ∧ low x ≠ 0 ∧ val g ∈ pool F)) ∧
      ∃ z ∈ missing (project j) false F tag, Leads F x z ∧ Leads F z (val g)

/-- No restriction on depth, masks, reuse or cancellation. -/
theorem allPrograms (h : Computes G) :
    ∃ F tag K, F.Sublist G ∧ wires G ⊆ wires F ∧ Profile F tag K ∧
      pair01 F tag + pair34 F tag ≤ overhead F tag ∧
      (pair01 F tag = 0 → Obstruction F tag) ∧
      (pair34 F tag = 0 → Obstruction34 F tag) ∧
      (¬Obstruction F tag → ¬Obstruction34 F tag → 85 ≤ F.length + K.length) ∧
      (F.length + K.length ≤ 83 → Obstruction F tag ∧ Obstruction34 F tag) ∧
      (lostCount false F tag = 0 → 1 ≤ pair01 F tag ∧ 1 ≤ pair34 F tag ∧
        85 ≤ F.length ∧ 85 ≤ G.length) ∧
      (G.length ≤ 84 → 0 < lostCount false F tag) ∧
      (Obstruction F tag ∨ 84 ≤ F.length + K.length) := by
  obtain ⟨F,f,K,s,v,a⟩ := allCircuits h
  have p : Forward F (F.map f) := ⟨asRun a.correct,a.fresh,a.record⟩
  have b := separateCosts a.fresh f
  have o : pair01 F f = 0 → Obstruction F f := by
    intro t
    apply cancellation p
    apply Classical.byContradiction
    intro n;have := first p n;omega
  have o3 : pair34 F f = 0 → Obstruction34 F f := by
    intro t
    apply Classical.byContradiction
    intro n;have := second p n;omega
  have y := a.cost
  have d := s.length_le
  have r := clean85 a.correct a.fresh a.record
  refine ⟨F,f,K,s,v,a,b,o,o3,?_,?_,?_,?_,?_⟩
  · intro u v
    have k := first p (fun t => u (cancellation p t))
    have l := second p v
    omega
  · intro u;exact ⟨o (by omega),o3 (by omega)⟩
  · intro t
    exact ⟨first p (noCross p (clearOf t)),second p (clear34 (clearOf t)),r t,Nat.le_trans (r t) d⟩
  · intro t;apply Nat.lt_of_not_ge;intro w;have := r (by omega);omega
  by_cases u : pair01 F f = 0
  · exact .inl (o u)
  exact .inr (by omega)

theorem witnessCheck :
    pair01 witness Example.tag = 2 ∧ pair34 witness Example.tag = 3 ∧
    overhead witness Example.tag = 5 ∧ lostCount false witness Example.tag = 0 ∧
    area (pool witness) witness = 11 ∧
    (witness.filter (work witness Example.tag)).length = 11 ∧
    (witness.filter (mix witness Example.tag)).length = 3 := by native_decide
#print axioms MC.Cut.Strip.Joint.clean85
#print axioms MC.Cut.Strip.Joint.allPrograms
#print axioms MC.Cut.Strip.Joint.witnessCheck
end MC.Cut.Strip.Joint
