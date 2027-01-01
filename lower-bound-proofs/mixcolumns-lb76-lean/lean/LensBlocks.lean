import LensNinety
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

/-- The six independent choices, keeping 0 with 1 and 3 with 4. -/
def blocks : List Nat := [0,2,3,5,6,7]
abbrev Policy := Option (Nat × Gate)
def permitted (F : List Gate) (r : Nat) : Policy → Prop
  | none => True
  | some (t,h) => LocalPivot F t h r
def use (F : List Gate) : Policy → Bundle.Plan
  | none => plan F
  | some (t,h) => rerun F t h
def pay (F : List Gate) : Policy → Nat → Gate → Bool
  | none => live F
  | some (t,h) => neededAt t h
def combine (F : List Gate) (D : Nat → Policy) : Bundle.Plan :=
  ⟨F,fun i => (use F (D (block i))).run i⟩
def due (F : List Gate) (D : Nat → Policy) (i : Nat) := pay F (D (block i)) i

theorem sameRoot (F : List Gate) (u : Policy) : (use F u).root = F := by
  rcases u with _|⟨t,h⟩ <;> rfl

theorem works (p : Valid F) (s : i ∈ positions) (u : Policy) (v : permitted F (block i) u) :
    Works (use F u) i := by
  rcases u with _|⟨t,h⟩
  · exact ⟨(validPlan p).ready _ s,(validPlan p).out _ s⟩
  exact doOne p v s

theorem compatible (F : List Gate) (D : Nat → Policy) (i : Nat) :
    Bundle.supply (combine F D) i = Bundle.supply (use F (D (block i))) i := by
  unfold Bundle.supply Bundle.carry Bundle.direct
  rw [sameRoot]
  simp only [combine];split
  next d => rw [blockEq d]
  rfl

theorem compatibleRun (p : Valid F) {D : Nat → Policy} (v : ∀ r, permitted F r (D r)) :
    Bundle.Valid (combine F D) := by
  refine ⟨p.ok.1,p.fr,?_,?_⟩
  · intro i a
    rw [compatible];exact (works p a _ (v _)).1
  intro i a
  rw [Bundle.stock,compatible]
  exact (works p a _ (v _)).2

theorem simultaneousPrice (p : Valid F) {D : Nat → Policy} (v : ∀ r, permitted F r (D r)) :
    88 + saving F (due F D) ≤ routedCost F := by
  have h := Bundle.cost88 (compatibleRun p v)
  have e : Bundle.size (combine F D) = fun i =>
      (F.filter fun g => privateAt F i g && due F D i g).length := by
    funext i
    simp only [Bundle.size,combine,due]
    rcases D (block i) with _|⟨t,g⟩
    · simp [use,pay,plan,sliced];rfl
    simp [use,pay,rerun,replay]
  rw [Bundle.totalCost,e] at h
  rw [bill F (due F D)]
  exact Nat.add_le_add_right h _

def lostIn (F : List Gate) (r : Nat) (u : Policy) :=
  ((slots F).filter fun w => (block w.1 == r) && !(pay F u w.1 w.2)).length

theorem splitSaving (F : List Gate) (D : Nat → Policy) (r : Nat) :
    lostIn F r (D r) =
    (((slots F).filter fun w => !(due F D w.1 w.2)).filter fun w => block w.1 == r).length := by
  rw [lostIn,List.filter_filter]
  congr 1;apply List.filter_congr
  intro w _
  by_cases a : block w.1 = r
  · simp [due,a]
  rw [show (block w.1 == r) = false by simpa];rfl

theorem sumSaving (F : List Gate) (D : Nat → Policy) :
    (blocks.map fun r => lostIn F r (D r)).sum ≤ saving F (due F D) := by
  have eq : (fun r => lostIn F r (D r)) =
      (fun r => (((slots F).filter fun w => !(due F D w.1 w.2)).filter fun w => block w.1 == r).length) :=
    funext (splitSaving F D)
  rw [eq,saving]
  generalize (slots F).filter _ = S
  have distribute (T : List Nat) (x : Nat × Gate) (Y : List (Nat × Gate)) :
      (T.map fun r => ((x::Y).filter fun w => block w.1 == r).length).sum =
      (T.filter fun r => block x.1 == r).length +
      (T.map fun r => (Y.filter fun w => block w.1 == r).length).sum := by
    induction T with
    | nil => simp
    | cons r T ih =>
      rw [List.map_cons,List.sum_cons,List.filter_cons,ih,List.map_cons,List.sum_cons,List.filter_cons]
      cases block x.1 == r <;> simp <;> omega
  induction S with
  | nil => simp [blocks]
  | cons a S ih =>
    have b : (blocks.filter fun r => block a.1 == r).length ≤ 1 := by
      apply rare ((show blocks.Nodup by decide).filter _)
      intro i m j n l
      have e := beq_iff_eq.mp (List.mem_filter.mp m).2
      have f := beq_iff_eq.mp (List.mem_filter.mp n).2
      omega
    rw [distribute,List.length_cons];omega

/-- Independently certified discounts add across the six blocks. -/
theorem additive (p : Valid F) (d : Nat → Nat)
    (h : ∀ r, ∃ u, permitted F r u ∧ d r ≤ lostIn F r u) :
    88 + (blocks.map d).sum ≤ routedCost F := by
  let D := fun r => Classical.choose (h r)
  have y (r) : permitted F r (D r) ∧ d r ≤ lostIn F r (D r) := Classical.choose_spec (h r)
  have b := simultaneousPrice p (D:=D) (fun r => (y r).1)
  have c := sumSaving F D
  have a (L : List Nat) : (L.map d).sum ≤ (L.map fun r => lostIn F r (D r)).sum := by
    induction L with
    | nil => simp
    | cons r L ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (y r).2 ih
  have := a blocks;omega

end
end MC.Cut.Strip.Lens
