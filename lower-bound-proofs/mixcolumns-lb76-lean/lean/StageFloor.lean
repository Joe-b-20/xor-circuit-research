import Complete94
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}
/-- A stripe can contribute at most three units. Its second unit needs
    a positive inner price, and the third requires a basis of even masks. -/
def points (d : Dict) :=
  if feeds d then 3 else if 0 < X innerB d then 2 else if d = 0 then 0 else 1

theorem tables : ∀ d : Dict,
    X endA d = cost d ∧ X endB d ≤ 2 ∧
    (X endB d = 2 ↔ feeds d) ∧ (X endB d = 0 ↔ d = 0) ∧
    (feeds d → X nearA d + 2 ≤ cost d) ∧
    points d ≤ cost d ∧ points d ≤ 3 ∧ (points d = 3 ↔ feeds d) ∧
    (points d = 0 ↔ d = 0) ∧ (points d ≤ 1 → X innerB d = 0) ∧
    (L Kind.step d ≠ 0 → 2 ≤ points d) := by native_decide

def credit (F : Plan) (j : Nat) := points (W F j)
def late (F : Plan) (j : Nat) := L Kind.step (W F j)

theorem stagePoints (F : Plan) (i : Nat) :
    credit F i ≤ cost (W F i) ∧ credit F i ≤ 3 ∧
    (credit F i = 3 ↔ feeds (W F i)) ∧ (credit F i = 0 ↔ W F i = 0) ∧
    (credit F i ≤ 1 → X innerB (W F i) = 0) ∧
    (late F i ≠ 0 → 2 ≤ credit F i) :=
  (tables (W F i)).2.2.2.2.2

/-- Two independent ways of pricing the same two tiles, before adding
    any constraints due to neighbouring runs. -/
theorem position (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i) :
    12 + feeExtra i ≤ size F i + cost (W F i) + X endB (W F (prev i)) ∧
    (feeds (W F i) → 12 + feeExtra i ≤ size F i + cost (W F i) + X innerB (W F (prev i))) := by
  obtain ⟨r,⟨k⟩⟩ := fullRun p m a
  change Back.Data (W F i) (W F (prev i)) (W F 7) _ _ _ at k
  have c := k.cf;have y := k.size
  constructor
  · have h := (tables (W F i)).1;have u := (rights r).1
    have p1 := k.ae;have p2 := k.be
    omega
  intro u
  have h := (tables (W F i)).2.2.2.2.1 u
  have g := (rights r).2.1;have p1 := k.ai;have p2 := k.bi
  omega

/-- Extra penalty for position 3 when stripe seven has too small a span. -/
theorem third (p : Valid F) (thin : ¬feeds (W F 7)) :
    16 ≤ size F 3 + cost (W F 3) + X endB (W F 2) := by
  have h : 3 ∈ positions := by decide
  have sp : extra 3 := by decide
  obtain ⟨wf,out⟩ := simpleRun p h (by decide)
  let I := (0:Mask)::stage F.root

  have pure := Back.purePlus p.fr
  obtain ⟨B,D,f,d,n⟩ := factor wf out
  rw [show (col 3).length = 4 from rfl] at n
  have p := fun x u => pure x (f.src u)
  let r := book 3 (D.map val ++ side (col 3))
  have cv (i : Nat) : cover (book i I) r (tile i 3 B) := by
    intro t u
    obtain ⟨w,s,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp s).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked 3 (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have eq (i : Nat) : mat (tile i 3 B) = view i 3 (col 3) := by
    rw [see];unfold view;rw [f.mat,f.mat,f.mat,f.mat]
  obtain ⟨a,b,c,z,_,s⟩ := facts 3 h
  have u := (eq 3).trans a
  have v := (eq (prev 3)).trans b
  have da := distinct (j:=3) h d p
  have db := distinct (j:=3) (s _ (List.mem_cons_of_mem _ List.mem_cons_self)) d p
  let C := if extra 3 then (tile 7 3 B).length else 0
  have size : (tile 3 3 B).length + (tile (prev 3) 3 B).length + C + cost r ≤ (F.run 3).length+4 := by
    have l := charges f.run 3
    rw [z,Nat.add_zero] at l
    change cost r ≤ D.length at l
    have y := sparse h p
    unfold uses lanes at y
    unfold C
    simp only [sp,if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y ⊢;omega
  have hi : 7 ∈ positions := by decide
  have n0 := sound (reverseChecks endA) (upEdge endA) u (nonzero _ _ _) da (cv 3)
  have n1 := sound (reverseChecks endB) (upEdge endB) v (nonzero _ _ _) db (cv _)
  have t := sound Zones.feedTest Zones.penaltyUp ((eq 7).trans (c sp)) (nonzero _ _ _)
    (distinct hi d p) (cv 7)
  have m := (rights r).1
  simp only [basePrice,goal,I,bookUnit] at n0 n1
  simp only [C,sp,if_true] at size
  simp only [Zones.penalty,I,bookUnit] at t
  have not7 : ¬feeds (book 7 (stage F.root)) := thin
  rw [if_neg not7] at t
  rw [(tables _).1] at n0
  have ne : prev 3 = 2 := by decide
  rw [ne] at n1 size
  change 16 ≤ (F.run 3).length + cost (book 3 (stage F.root)) + X endB (book 2 (stage F.root))
  omega

def restPrice (F : Plan) (i : Nat) := if freePos i then 0 else late F i

theorem account (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i) :
    size F i + cost (W F i) + late F (prev i) ≤
      10 + feeExtra i + toll F i + restPrice F i := by
  have e : ¬freePos (prev i) :=
    (show ∀ i ∈ positions, ¬dropHigh i → ¬freePos (prev i) by native_decide) _ m a
  have pay : cost (W F i) ≤ Joint.paid F.root i := entryPrice p.fr m
  unfold toll Joint.margin delta
  rw [Joint.fee,feeAt,if_neg a,if_neg e,billAt,if_neg a,needed]
  unfold restPrice feeExtra late W
  unfold W at pay
  by_cases f : freePos i
  · rw [if_pos f,if_pos f,(budgets _).2.2.1];omega
  rw [if_neg f,if_neg f];omega

theorem ordinaryCost (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i) :
    2 + late F (prev i) ≤ toll F i + restPrice F i + X endB (W F (prev i)) ∧
    (feeds (W F i) → 2 + late F (prev i) ≤ toll F i + restPrice F i + X innerB (W F (prev i))) := by
  have z := account p m a
  obtain ⟨v,w⟩ := position p m a
  exact ⟨by omega,fun h => by have := w h;omega⟩

theorem sparseCost (p : Valid F) (thin : ¬feeds (W F 7)) :
    3 + late F 2 ≤ toll F 3 + X endB (W F 2) := by
  have z := account p (i:=3) (by decide) (by decide)
  rw [show prev 3 = 2 by decide,show feeExtra 3 = 3 by decide] at z
  have := third p thin;rw [restPrice,if_pos (by decide)] at z;omega

end
end MC.Cut.Strip.Bundle.Stage
