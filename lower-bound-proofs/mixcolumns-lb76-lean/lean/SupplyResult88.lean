import Supply88
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 6500000
set_option maxRecDepth 15000
variable {G F : List Gate} {tag : Gate → Mask}
noncomputable section
open Classical

theorem direct88 (p : Valid F) : 88 + absent F ≤ F.length + repeats F := by
  have := route88 p
  have := balance F
  omega

theorem balanced88 (p : Valid F) (b : repeats F ≤ absent F) : 88 ≤ F.length := by
  have := direct88 p
  omega

theorem sharp88 : (∀ F, Valid F → repeats F ≤ absent F → 88 ≤ F.length) ∧
    Valid witness ∧ witness.length = 88 ∧ repeats witness = 0 ∧ absent witness = 0 :=
  ⟨fun _ => balanced88, validWitness,size88,countWitness.2⟩

theorem noLoss88 (h : Computes F) (fr : Fresh F) (t : Record F (originKey false) (F.map tag))
    (l : lostCount false F tag = 0) : 88 ≤ F.length := by
  have p : Valid F := ⟨h,fr⟩
  exact balanced88 p (by rw [cleanZero p (tag:=tag) ⟨asRun h,fr,t⟩ l];omega)

theorem path88 (h : Computes G) (t : Stays G) : 88 ≤ G.length := by
  obtain ⟨F,s,w,r,v⟩ := reduce h.1
  have p : Valid F := ⟨⟨w,fun x m => v (h.2 _ m)⟩,r⟩
  have y : Stays F := by
    intro i u z a x b k
    apply t _ u _ a _ b
    clear a
    induction k with
    | here => exact .here
    | via _ m e ih => exact .via ih (s.subset m) e
  exact Nat.le_trans (balanced88 p (by rw [staysZero p y];omega)) s.length_le

theorem zone88 (p : Zones.Local F) : 88 + absent F ≤ F.length := by
  have h := direct88 ⟨p.ok,p.fr⟩
  rw [localZero p,Nat.add_zero] at h
  exact h

theorem closed88 (h : Computes G) (c : Zones.ClosedAt G) : 88 ≤ G.length := by
  obtain ⟨F,s,w,r,v⟩ := reduce h.1
  have k := zone88 (F:=F) ⟨⟨w,fun x m => v (h.2 _ m)⟩,r,fun g m => c _ (s.subset m)⟩
  have := s.length_le;omega

theorem rebuilt88 (h : Computes G) :
    88 + absent (Zones.rebuild G outputs) + Zones.blanks G ≤ G.length + Zones.copies G := by
  obtain ⟨p,k,_⟩ := Zones.unrestrictedLedger h
  have := zone88 p;omega

/-- Simultaneous obstructions on one and the same fresh circuit. -/
theorem obstruction88 (h : Computes G) (n : G.length ≤ 87) :
    ∃ F tag K, F.Sublist G ∧ wires G ⊆ wires F ∧ Profile F tag K ∧
      76 ≤ F.length ∧ 0 < lostCount false F tag ∧
      88 + absent F ≤ F.length + repeats F ∧ repeats F ≤ exposure F ∧
      88 + absent (Zones.rebuild F outputs) + Zones.blanks F ≤ F.length + Zones.copies F ∧
      absent F < repeats F ∧ Zones.blanks F < Zones.copies F ∧
      ¬Stays G ∧ ¬Zones.ClosedAt G ∧ Zones.blanks G < Zones.copies G := by
  obtain ⟨F,f,K,s,v,a⟩ := allCircuits h
  have p : Valid F := ⟨a.correct,a.fresh⟩
  have d := direct88 p
  have b := rebuilt88 p.ok
  have y := rebuilt88 h
  have e := s.length_le
  have k : 0 < lostCount false F f := by
    apply Nat.lt_of_not_ge;intro l
    have := noLoss88 p.ok p.fr a.record (by omega);omega
  exact ⟨F,f,K,s,v,a,MC.unrestricted76 p.ok,k,d,upperExposure p,b,by omega,by omega,
    fun x => by have := path88 h x;omega,
    fun x => by have := closed88 h x;omega,by omega⟩

/-- The remaining inequality compares exactly the net repeat count to the
excess routed cost. It is equivalent to unrestricted optimality. -/
theorem gap88 : MC.Optimal88 ↔
    ∀ F, Valid F → repeats F ≤ (routedCost F - 88) + absent F := by
  constructor
  · intro h F p
    have := balance F;have := h.2 F p.ok;omega
  intro k
  refine ⟨MC.upper88,fun G h => ?_⟩
  obtain ⟨F,s,w,r,v⟩ := reduce h.1
  have p : Valid F := ⟨⟨w,fun x m => v (h.2 _ m)⟩,r⟩
  have := k F p;have := route88 p;have := balance F;have := s.length_le;omega
#print axioms direct88
#print axioms sharp88
#print axioms noLoss88
#print axioms path88
#print axioms closed88
#print axioms rebuilt88
#print axioms obstruction88
#print axioms gap88
end
end MC.Cut.Strip.Routes
