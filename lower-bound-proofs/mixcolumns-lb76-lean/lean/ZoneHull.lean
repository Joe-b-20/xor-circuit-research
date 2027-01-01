import ZoneBound
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
variable {y z : Mask} {W : Word}

/-- Largest projection common to every output group containing x.
The empty intersection is the whole space. -/
def meet (x : Mask) : List Nat → Mask
  | [] => 0xffffffff
  | j :: js => if insideZone j x then footprint j &&& meet x js else meet x js
def hull (x : Mask) := meet x positions

theorem within (x : Mask) : x &&& hull x = x := by
  unfold hull
  generalize positions = s
  induction s with
  | nil => rw [meet];bv_decide
  | cons i s ih =>
    rw [meet];split
    next a =>
      rw [← BitVec.and_assoc,beq_iff_eq.mp a,ih]
    exact ih

theorem subsetHull (l : Mask) (s : List Nat)
    (p : ∀ j ∈ s, insideZone j x → insideZone j l) : l &&& meet x s = l := by
  induction s with
  | nil => rw [meet];bv_decide
  | cons i s ih =>
    have a := ih (fun j u => p j (List.mem_cons_of_mem _ u))
    rw [meet];split
    next e => rw [← BitVec.and_assoc,beq_iff_eq.mp (p i List.mem_cons_self e),a]
    exact a

theorem meetZone (s : List Nat) (h : j ∈ s) (u : insideZone j x) :
    insideZone j (meet x s) := by
  apply beq_iff_eq.mpr
  induction s with
  | nil => contradiction
  | cons i s ih =>
    rw [meet]
    rcases List.mem_cons.mp h with rfl|h
    · rw [if_pos u];bv_decide
    have w := ih h
    split
    · bv_decide
    exact w

theorem projectIn (v : j ∈ positions) (h : insideZone j x) (y : Mask) :
    insideZone j (y &&& hull x) := by
  apply beq_iff_eq.mpr
  rw [BitVec.and_assoc,show hull x &&& footprint j = hull x from beq_iff_eq.mp (meetZone _ v h)]

theorem refineHull (h : y &&& hull x = y) : hull y &&& hull x = hull y := by
  apply subsetHull
  intro i u m
  exact meetZone _ u (by rw [← h]; exact projectIn u m y)

theorem projects (x y : Mask) : y &&& hull (y &&& hull x) = y &&& hull x := by
  have u := refineHull (x:=x) (y:=y &&& hull x) (by bv_decide)
  have v := within (y &&& hull x)
  bv_decide

def ready (F : List Gate) (x : Mask) := (wires F).any (fun y => y &&& hull x == x)
def Supported (F : List Gate) (W : Word) := ∀ x ∈ W, x ≠ 0 ∧ ready F x
def dueNow (F : List Gate) (W : Word) := W.filter fun x => !ready F x
def fragment (g : Gate) (x : Mask) : Gate := (g.1 &&& hull x, g.2 &&& hull x)
def needs (g : Gate) (F : List Gate) (W : Word) :=
  Short.distinct ((W.filter (ready F)) ++ (dueNow F W).flatMap fun x =>
    [(fragment g x).1,(fragment g x).2])

theorem readyWire (h : x ∈ wires F) : ready F x :=
  List.any_eq_true.mpr ⟨x,h,beq_iff_eq.mpr (within x)⟩
theorem maskedWire (h : y ∈ wires F) (x : Mask) : ready F (y &&& hull x) :=
  List.any_eq_true.mpr ⟨y,h,beq_iff_eq.mpr (projects x y)⟩

theorem initial (s : Supported [] W) : W ⊆ inputs := by
  intro x h
  obtain ⟨v,k⟩ := s _ h
  obtain ⟨y,m,b⟩ := List.any_eq_true.mp k
  change y ∈ inputs at m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  have eq := beq_iff_eq.mp b
  rw [BitVec.and_comm] at eq
  change hull x &&& BitVec.twoPow 32 i = x at eq
  rw [BitVec.and_twoPow] at eq
  split at eq
  · exact eq ▸ m
  exact (v eq.symm).elim

theorem neededHere (s : Supported (g::F) W) (a : x ∈ dueNow F W) :
    val g &&& hull x = x ∧ val (fragment g x) = x ∧ ready F x = false := by
  obtain ⟨m,h⟩ := List.mem_filter.mp a
  have b : ready F x = false := by simpa using h
  obtain ⟨y,v,u⟩ := List.any_eq_true.mp (s _ m).2
  rcases List.mem_cons.mp v with rfl|l
  · have e := beq_iff_eq.mp u
    refine ⟨e,?_,b⟩
    exact Eq.trans (show val (fragment g x) = val g &&& hull x by unfold val fragment;dsimp;bv_decide) e
  have n : ready F x := List.any_eq_true.mpr ⟨y,l,u⟩
  rw [b] at n;contradiction

theorem splitOperands (w : wellFormed (g::F)) (s : Supported (g::F) W)
    (a : x ∈ dueNow F W) :
    (fragment g x).1 ≠ 0 ∧ (fragment g x).2 ≠ 0 := by
  obtain ⟨_,e,b⟩ := neededHere s a
  obtain ⟨⟨l,r⟩,_⟩ := wf_cons.mp w
  have n : ¬ready F x := by simp [b]
  unfold val at e
  constructor
  · intro z
    simp [z] at e
    exact n (e ▸ (show ready F (fragment g x).2 from maskedWire r x))
  intro z
  simp [z] at e
  exact n (e ▸ (show ready F (fragment g x).1 from maskedWire l x))

theorem supportedNext (w : wellFormed (g::F)) (s : Supported (g::F) W) :
    Supported F (needs g F W) := by
  intro x m
  obtain ⟨⟨l,r⟩,_⟩ := wf_cons.mp w
  rcases List.mem_append.mp (mem_distinct.mp m) with h|h
  · exact ⟨(s _ (List.mem_filter.mp h).1).1,(List.mem_filter.mp h).2⟩
  obtain ⟨y,u,v⟩ := List.mem_flatMap.mp h
  have d := splitOperands w s u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl
  · exact ⟨d.1,maskedWire l y⟩
  exact ⟨d.2,maskedWire r y⟩
end MC.Cut.Strip.Zones
