import SupplyCases
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 7000000
set_option maxRecDepth 14000
variable {G F : List Gate} {tag : Gate → Mask}
noncomputable section
open Classical

theorem staysZero (p : Valid F) (t : Stays F) : repeats F = 0 := by
  have empty (g : Gate) : foreign F g = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i m e
    obtain ⟨⟨y,b,k⟩,n⟩ := of_decide_eq_true e
    apply n
    intro x q a
    apply t _ m _ b _ q
    clear b
    induction k with
    | here => exact a
    | via _ l d ih => exact .via ih l d
  have z : exposure F = 0 := zeros (by
    intro n m
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
    rw [empty];rfl)
  have := upperExposure p
  omega

theorem localZero (p : Zones.Local F) : repeats F = 0 := by
  apply staysZero ⟨p.ok,p.fr⟩
  intro j m y h
  exact Zones.confined p m (List.all_eq_true.mp (Zones.zoneSeeds _ m).2.1 _ h)

theorem cleanZero (e : Valid F) (p : Forward F (F.map tag)) (l : lostCount false F tag = 0) :
    repeats F = 0 := by
  have y := dirtyCount F tag
  have v := cap p
  rw [show (dirty F tag).length = 0 by omega,Nat.mul_zero] at v
  have := upperExposure e;omega

theorem stays88 (p : Valid F) (s : Stays F) (f : Funded F) : 88 ≤ F.length :=
  paid88 p f (by rw [staysZero p s];omega)

theorem clean88 (p : Valid F) (r : Record F (originKey false) (F.map tag))
    (l : lostCount false F tag = 0) (f : Funded F) : 88 ≤ F.length :=
  paid88 p f (by rw [cleanZero (tag:=tag) p ⟨asRun p.ok,p.fr,r⟩ l];omega)

def gap (F : List Gate) := if Exceptional F then 0 else 1

theorem upgraded (p : Valid F) : 87 + gap F ≤ routedCost F := by
  have h := route87 p
  unfold gap;split
  · omega
  next e =>
    have : routedCost F ≠ 87 := fun u => e (classify87 p u)
    omega

theorem both (p : Valid F) :
    87 + gap F + absent F ≤ F.length + repeats F ∧
    87 + gap (Zones.rebuild F outputs) + absent (Zones.rebuild F outputs) + Zones.blanks F ≤
      F.length + Zones.copies F := by
  obtain ⟨v,k,_⟩ := Zones.unrestrictedLedger p.ok
  have a := upgraded p
  have b := balance F
  have y := localZero v
  have u := upgraded ⟨v.ok,v.fr⟩
  have x := balance (Zones.rebuild F outputs)
  omega

/-- The second test includes uncharged gates even in the reconstructed circuit. -/
theorem frontier88 (h : Computes G) (x : G.length ≤ 87) :
    ∃ F tag K, F.Sublist G ∧ wires G ⊆ wires F ∧ Profile F tag K ∧
      76 ≤ F.length ∧
      87 + gap F + absent F ≤ F.length + repeats F ∧
      87 + gap (Zones.rebuild F outputs) + absent (Zones.rebuild F outputs) + Zones.blanks F ≤
        F.length + Zones.copies F ∧
      (repeats F ≤ absent F → F = G ∧ G.length = 87 ∧ routedCost F = 87 ∧
        repeats F = absent F ∧ Exceptional F) ∧
      (88 ≤ routedCost F → 0 < lostCount false F tag ∧
        88 + absent F ≤ F.length + repeats F) ∧
      (Zones.copies F ≤ Zones.blanks F → F = G ∧ G.length = 87 ∧
        (Zones.rebuild F outputs).length = 87 ∧ Exceptional (Zones.rebuild F outputs)) := by
  obtain ⟨F,f,K,s,w,a,r,b,l,c,_,_,_,_⟩ := allPrograms h
  have p : Valid F := ⟨a.correct,a.fresh⟩
  have y := s.length_le
  obtain ⟨u,v⟩ := both p
  refine ⟨F,f,K,s,w,a,MC.unrestricted76 a.correct,u,v,?_,?_,?_⟩
  · intro j
    exact ⟨s.eq_of_length (by omega),by omega,by omega,by omega,classify87 p (by omega)⟩
  · intro j
    refine ⟨Nat.lt_of_not_ge fun d => ?_,by omega⟩
    have q : Forward F (F.map f) := ⟨asRun a.correct,a.fresh,a.record⟩
    have := cleanZero p q (by omega)
    omega
  intro j
  obtain ⟨m,e,_⟩ := Zones.unrestrictedLedger a.correct
  have t := localZero m
  have g : Valid (Zones.rebuild F outputs) := ⟨m.ok,m.fr⟩
  have k := balance (Zones.rebuild F outputs)
  have z := route87 g
  exact ⟨s.eq_of_length (by omega),by omega,by omega,classify87 g (by omega)⟩

/-- Either a tight case survives both counts, or at least one count must
overcharge. This criterion quantifies over all fresh programs. -/
theorem remaining : MC.Optimal88 ↔
    (∀ F, Valid F → F.length ≤ 87 → Exceptional F → repeats F ≤ absent F → False) ∧
    (∀ F, Valid F → F.length ≤ 87 → absent F < repeats F →
      87 + gap (Zones.rebuild F outputs) + absent (Zones.rebuild F outputs) + Zones.blanks F ≤
        F.length + Zones.copies F → False) := by
  constructor
  · intro h
    constructor <;> intro F p x <;> have := h.2 F p.ok <;> omega
  rintro ⟨a,b⟩
  refine ⟨MC.upper88,fun G h => Nat.le_of_not_gt fun x => ?_⟩
  obtain ⟨F,_,_,s,_,k,_,_,y,d,_⟩ := frontier88 h (by omega)
  have p : Valid F := ⟨k.correct,k.fresh⟩
  have z : F.length ≤ 87 := Nat.le_trans s.length_le (by omega)
  by_cases v : repeats F ≤ absent F
  · exact a F p z (d v).2.2.2.2 v
  exact b F p z (by omega) y
#print axioms both
#print axioms frontier88
#print axioms remaining
end
end MC.Cut.Strip.Routes
