import JointTwelve
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {tag : Gate → Mask} {g : Gate} {x : Mask} {i j : Nat}

theorem pairStronger (p : Forward F (F.map tag)) (n : ¬Crosses F tag)
    (t : surplus F tag 1 = 0 ∨ book 1 (stage F) ∈ Back.nearSet) :
    2 ≤ pair01 F tag := by
  obtain ⟨a,b,c⟩ := poolFacts p.fr
  have z := firstBudget p n
  have y := (margins p.fr).2.1
  rw [pair01,surplus,show billAt 0 = 14 by decide]
  by_cases k : surplus F tag 1 = 0
  · have i := Twelve.twelve p.ok.1 c b (goalsIn p n) (mustPay p k)
    omega
  by_cases j : surplus F tag 1 ≤ 1
  · obtain ⟨Q,w,o,v⟩ := usableForward p rfl a c (j:=1) (by decide)
    have r : portion (pool F) tag F 1 ≤ volume F tag 1 + saving (pool F) F tag 1 :=
      partitionEach (pay (pool F) tag 1) (saved (pool F) F tag 1) F
    have l := Right.firstCap (stage F) 1 (.inl rfl) (volume F tag 1) j
    have per : Permits (stage F) (0::pool F) 1 := by
      have d := (boxInfo (stage F) 1 F).2.1
      rw [if_pos (by decide)] at d
      intro x m
      rcases List.mem_cons.mp m with rfl|s
      · exact .inr (by decide)
      exact d _ s
    have i := Right.takes11 p.ok.1 c b (goalsIn p n) (stageInfo p.fr).2.2.1 per
      (fun _ m _ => List.mem_cons.mp m) (t.resolve_left k) w o (by omega)
    omega
  omega

theorem count86 (p : Forward F (F.map tag)) (n : ¬Crosses F tag)
    (c : ¬Obstruction34 F tag) : 3 ≤ overhead F tag := by
  unfold overhead
  rw [←splitSpare]
  refine Right.charge (q:=volume F tag) p.fr _ _ ?_ _ (fun _ => rfl)
    (pairStronger p n) ?_
  · intro i s
    have m : i ∈ positions := by rcases s with rfl|rfl <;> decide
    obtain ⟨Q,w,o,l⟩ := Back.other p rfl m
    rw [Back.unchangedGroup _ _ (by rcases s with rfl|rfl <;> decide)] at l
    have d := Back.pack m (Back.purePlus p.fr) w o l
    simp only [Back.bookUnit] at d;exact d
  intro z t
  have a := twelve3 p c z t
  have b := three p (quiet3 c)
  have d := combined3 p (quiet3 c)
  have y := (margins p.fr).2.2
  rw [surplus,show billAt 3 = 17 by decide];omega

theorem clean86 (h : Computes F) (fr : Fresh F) (r : Record F (originKey false) (F.map tag))
    (n : lostCount false F tag = 0) : 86 ≤ F.length := by
  have p : Forward F (F.map tag) := ⟨asRun h,fr,r⟩
  have a := count86 p (noCross p (clearOf n)) (clear34 (clearOf n))
  have t := (clean h fr r n).2
  omega

theorem crossings (h : Computes G) :
    ∃ F tag K, F.Sublist G ∧ wires G ⊆ wires F ∧ Profile F tag K ∧
      (F.length + K.length ≤ 85 → Obstruction F tag ∨ Obstruction34 F tag) ∧
      (G.length ≤ 85 → 0 < lostCount false F tag) := by
  obtain ⟨F,f,K,s,v,a⟩ := allCircuits h
  have p : Forward F (F.map f) := ⟨asRun a.correct,a.fresh,a.record⟩
  refine ⟨F,f,K,s,v,a,?_,?_⟩
  · intro t
    by_cases b : Obstruction34 F f
    · exact .inr b
    apply Or.inl
    apply cancellation p
    apply Classical.byContradiction
    intro n
    have := count86 p n b
    have := a.cost
    omega
  intro t
  apply Nat.lt_of_not_ge;intro x
  have := clean86 a.correct a.fresh a.record (by omega)
  have := s.length_le;omega

#print axioms MC.Cut.Strip.Joint.clean86
#print axioms MC.Cut.Strip.Joint.crossings
end MC.Cut.Strip.Joint
