import TrailPressure
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

theorem sameSource (p : Valid F) (m : g ∈ F) (ch : Child h g) :
    place F (val h) (place F (val g) j) = place F (val h) j := by
  conv => lhs;arg 3;unfold place
  split
  next d =>
    obtain ⟨l,b⟩ := sealBox p.fr (stageInfo p.fr).2.2.2.1 j g m d.2
    have y : val h ∈ box (stage F) j F := by
      rcases ch with e|e <;> rw [e] <;> assumption
    simp [place,(prevPlain d.1).1,d.1,y]
  rfl

/-- A path crossing a handoff has an actual charged successor at the
correct source occurrence. This also holds for circuits of cost above 90. -/
theorem successor (p : Valid F) (e : Mark F t a) : ∃ b, Sends F t a b := by
  obtain ⟨i,h⟩ := a
  obtain ⟨m,u,d,w⟩ := e
  change i ∈ usesAt F h at u
  change awayAt i t at d
  change (val h).getLsbD t = true at w
  obtain ⟨j,s,⟨y,f,r⟩,eq⟩ := placeOf u
  have v := placedView (val h) (nonstage u) j
  rw [eq] at v
  have z : (rest i (val h)).getLsbD t := restBit.mpr ⟨d,w⟩
  have a : awayAt j t := (restBit.mp (show (rest j (val h)).getLsbD t by
    simpa only [Flow.rest,v] using z)).1
  have n : val h ≠ y := by
    intro k;subst y
    rw [offTarget s a f] at w;contradiction
  obtain ⟨g,l,k,b⟩ := childPath r n
  have o : val g ∉ stage F := by
    intro r
    obtain ⟨v1,v2⟩ := (stageInfo p.fr).2.2.2.1 g l r
    apply nonstage u
    rcases k with z|z <;> rw [z] <;> assumption
  exact ⟨(_,g),l,charged s (decide_eq_true (.inl ⟨y,f,b⟩)) o,moved a,k,
    (sameSource p l (h:=h) (j:=j) k).trans eq⟩

theorem inRegion (w : Sends F t a b) : block b.1 = block a.1 :=
  (blockPlace F (val a.2) b.1).symm.trans (congrArg block w.2.2.2.2)

theorem lastUnique (p : Valid F) (s : routedCost F ≤ 90) (q : Good F c) :
    ∃ b, Sends F c.t (tip c) b ∧ laterLoss F c = [b] ∧
      (bridgeSet F c).length + 1 = (ends F c).length ∧
      (ends F c).length = (preLoss F c).length ∧
      Bundle.totalCost (build F c) = 88 := by
  obtain ⟨b,y⟩ := successor p q.mark
  have z := q.skipped y
  have u := q.bound
  have a : laterLoss F c = [b] := by
    generalize laterLoss F c = L at z u ⊢
    cases L with
    | nil => contradiction
    | cons h L =>
      have n : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at u;omega)
      rw [n] at z ⊢;rw [List.mem_singleton.mp z]
  have l := q.price
  have e := q.payment
  rw [a,List.length_cons,List.length_nil] at l e
  have := q.bridgesBound;have := q.credit;have := q.invoice;have := Bundle.cost88 q.planOK
  exact ⟨b,y,a,by omega,by omega,by omega⟩

end
end MC.Cut.Strip.Trail
