import TrailReplay
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

def dueHere (F : List Gate) (c : Point) (j : Nat) (g : Gate) :=
  if g ∈ front F c j then Lens.live F j g else needed F c j g
def laterLoss (F : List Gate) (c : Point) :=
  (slots F).filter fun a => decide (a.2 ∈ back F c a.1 ∧ ¬needed F c a.1 a.2)
def preLoss (F : List Gate) (c : Point) :=
  (slots F).filter fun a => decide (a.2 ∈ front F c a.1 ∧ ¬Lens.live F a.1 a.2)

theorem Good.size (q : Good F c) (j : Nat) :
    Bundle.size (build F c) j =
    (F.filter fun g => privateAt F j g && dueHere F c j g).length +
      (if j = c.i then (bridgeSet F c).length else 0) := by
  have e : (F.filter fun g => privateAt F j g && dueHere F c j g) =
      ((back F c j).filter fun g => privateAt F j g && needed F c j g) ++
      ((front F c j).filter (payAt F j)) := by
    have z (P : Gate → Bool) : F.filter P = (back F c j).filter P ++ (front F c j).filter P :=
      by rw [←List.filter_append,←q.decomp]
    rw [z];congr 1
    · exact List.filter_congr fun g m => by simp [dueHere,(q.dom j).2.2 _ m]
    exact List.filter_congr fun g m => by simp [payAt,dueHere,m]
  rw [e]
  by_cases y : j = c.i <;>
    simp [Bundle.size,build,finish,start,bridges,early,sliced,y] <;> omega

theorem plusOne (P : Nat → Nat) (L : List Nat) (n : L.Nodup) (m : Nat) (i : Nat) :
    (L.map (fun j => P j + if j = i then m else 0)).sum =
    (L.map P).sum + if i ∈ L then m else 0 := by
  induction L with
  | nil => simp
  | cons j L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    rw [List.map_cons,List.sum_cons,ih b,List.map_cons,List.sum_cons]
    by_cases z : j = i
    · subst j;simp [a];omega
    simp [z,Ne.symm z,Nat.add_assoc]

theorem Good.invoice (q : Good F c) :
    Bundle.totalCost (build F c) + Lens.saving F (dueHere F c) =
    routedCost F + (bridgeSet F c).length := by
  have e : Bundle.size (build F c) = fun j =>
      (F.filter fun g => privateAt F j g && dueHere F c j g).length +
        (if j = c.i then (bridgeSet F c).length else 0) := funext q.size
  rw [Bundle.totalCost,e,plusOne _ positions List.nodup_range,if_pos q.pos,Lens.bill F (dueHere F c)]
  change kept F + _ + _ = _
  omega

theorem Good.payment (q : Good F c) :
    (preLoss F c).length + (laterLoss F c).length ≤ Lens.saving F (dueHere F c) := by
  apply MC.Cut.disjoint
  · intro a m
    obtain ⟨u,l⟩ := of_decide_eq_true m
    simp [dueHere,u,l]
  · intro a m
    obtain ⟨u,l⟩ := of_decide_eq_true m
    simp [dueHere,(q.dom _).2.2 _ u,l]
  intro a u v
  exact (q.dom _).2.2 _ (of_decide_eq_true v).1 (of_decide_eq_true u).1

theorem Good.bridgesBound (q : Good F c) :
    (bridgeSet F c).length + 1 ≤ (ends F c).length := by
  have l : tip c ∈ ends F c := List.mem_filter.mpr ⟨slot q.mark.1 q.mark.2.1,
    decide_eq_true ⟨q.tipEarly,q.tipEnds⟩⟩
  have z : (tip c :: bridgeSet F c).Nodup := List.nodup_cons.mpr
    ⟨fun y => (of_decide_eq_true (List.mem_filter.mp y).2).1 rfl,
     ((slotsDistinct q.ok).filter _).filter _⟩
  exact subLen z (fun _ u => (List.mem_cons.mp u).elim (fun e => e ▸ l)
    (fun d => (List.mem_filter.mp d).1))

theorem Good.credit (q : Good F c) : (ends F c).length ≤ (preLoss F c).length := by
  apply Nat.le_trans q.cover
  apply subLen ((slotsDistinct q.ok).filter _)
  intro a m
  obtain ⟨u,l⟩ := List.mem_filter.mp m
  obtain ⟨e,y⟩ := of_decide_eq_true l
  exact List.mem_filter.mpr ⟨u,decide_eq_true ⟨e.1,y⟩⟩

/-- The price bound keeps all prefix and suffix losses and counts only
those repairs which can actually be built at the selected group. -/
theorem Good.price (q : Good F c) :
    88 + (preLoss F c).length + (laterLoss F c).length ≤
      routedCost F + (bridgeSet F c).length := by
  have := Bundle.cost88 q.planOK
  have := q.invoice
  have := q.payment
  omega

theorem Good.bound (q : Good F c) :
    89 + (laterLoss F c).length ≤ routedCost F := by
  have := q.price;have := q.bridgesBound;have := q.credit;omega

end
end MC.Cut.Strip.Trail
