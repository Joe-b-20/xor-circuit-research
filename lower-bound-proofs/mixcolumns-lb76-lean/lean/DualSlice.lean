import DualFloor
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
variable {t : Bool} {F T : List Gate} {U : Word} {d : Vector} {D : Test}

def seenAt (x : Mask) (L : Word) := parity (fun y => x == y) L

theorem seeAppend (x : Mask) (L R : Word) :
    seenAt x (L ++ R) = (seenAt x L ^^ seenAt x R) := parity_append _ _ _

theorem seenMem {x : Mask} {L : Word} (i : seenAt x L = true) : x ∈ L := by
  induction L with
  | nil => simp [seenAt,parity] at i
  | cons y L ih =>
    change ((x == y) ^^ seenAt x L) = true at i
    by_cases h : x = y
    · simp [h]
    rw [beq_eq_false_iff_ne.mpr h,Bool.false_xor] at i
    exact List.mem_cons_of_mem _ (ih i)

theorem seeUnit (a : Additive D) (x y r : Mask) :
    D (unitV y r x) = ((x == y) && D r) := by
  by_cases e : x = y
  · subst x;simp [unitV]
  rw [unitV,if_neg (Ne.symm e),nullTest a,beq_eq_false_iff_ne.mpr e];rfl

theorem seeBump (a : Additive D) (g : Gate) (x r : Mask) :
    D (bump g r x) = (seenAt x (eqn g) && D r) := by
  simp only [bump,addV,a _ _,seeUnit a,seenAt,eqn,parity,List.foldr_cons,List.foldr_nil]
  bv_decide

/-- Project the entire record through a single linear functional. -/
theorem slice (rec : Record F d U) (a : Additive D) :
    ∃ L : List Gate, L.Sublist F ∧ L.length = (U.filter D).length ∧
      ∀ x, D (d x) = seenAt x (L.flatMap eqn) := by
  induction rec with
  | nil => exact ⟨[],.slnil,rfl,fun _ => nullTest a⟩
  | @step G b V g r s ih =>
    obtain ⟨L,m,n,q⟩ := ih
    cases v : D r
    · refine ⟨L,.cons _ m,by simp [v,n],?_⟩
      intro x
      rw [addV,a,seeBump a,v,q,Bool.and_false,Bool.false_xor]
    refine ⟨g::L,.cons₂ _ m,by simp [v,n],?_⟩
    intro x
    rw [addV,a,seeBump a,v,q,Bool.and_true,List.flatMap_cons,seeAppend]

def outer (t : Bool) (G : List Gate) := (G.flatMap eqn).filter (core t).contains
def unpaired (t : Bool) (G : List Gate) := (G.filter fun g => !bb t g).flatMap eqn
def inner (t : Bool) (G : List Gate) := (unpaired t G).filter markEven

theorem bbLabel {g : Gate} (s : bb t g) (x : Mask) (o : oddMask x = false) :
    seenAt x (eqn g) = (x == label g) := by
  have r (y : Mask) (m : y ∈ core t) : (x == y) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    rw [h,boundary_odd _ _ m] at o
    exact Bool.false_ne_true o.symm
  simp only [bb,edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,kindB] at s
  have v : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  simp only [seenAt,eqn,parity,List.foldr_cons,List.foldr_nil,Bool.xor_false]
  rcases s with (⟨i,j⟩|⟨i,j⟩)|⟨i,j⟩
  · rw [label,if_pos (boundary_odd _ _ i),if_pos (boundary_odd _ _ j),r _ i,r _ j];simp
  · have y := boundary_odd _ _ j
    rw [v,boundary_odd _ _ i] at y
    have n : oddMask g.2 = false := by simpa using y
    rw [label,if_pos (boundary_odd _ _ i),if_neg (by simp [n]),r _ i,r _ j];simp
  have y := boundary_odd _ _ j
  rw [v,boundary_odd _ _ i] at y
  have n : oddMask g.1 = false := by simpa using y
  rw [label,if_neg (by simp [n]),r _ i,r _ j];simp

theorem splitSeen (x : Mask) (o : oddMask x = false) (t : Bool) (G : List Gate) :
    seenAt x (G.flatMap eqn) = (seenAt x (listed t G) ^^ seenAt x (unpaired t G)) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [List.flatMap_cons,seeAppend,ih]
    cases i : bb t g
    · have s : listed t (g::G) = listed t G := by simp [listed,i]
      have u : unpaired t (g::G) = eqn g ++ unpaired t G := by simp [unpaired,i]
      rw [s,u,seeAppend];bv_decide
    have s : listed t (g::G) = label g :: listed t G := by simp [listed,i]
    have u : unpaired t (g::G) = unpaired t G := by simp [unpaired,i]
    rw [s,u,bbLabel i x o]
    change _ = (((x == label g) ^^ seenAt x (listed t G)) ^^ seenAt x (unpaired t G))
    bv_decide

theorem paid {L : List Gate} (nd : (listed t L).Nodup)
    (f : ∀ x, D (originKey t x) = seenAt x (L.flatMap eqn)) (a : Additive D) :
    (listed t L).length ≤ (inner t L).length := by
  apply subLen nd
  intro x m
  have o := listedEven m
  have no : x ∉ core t := fun i => Bool.false_ne_true (o.symm.trans (boundary_odd t x i))
  have y := f x
  rw [away no,nullTest a,splitSeen x o t] at y
  have v : seenAt x (listed t L) = true := by
    have r := parity_perm (List.perm_cons_erase m) (fun z => x == z)
    have z : seenAt x ((listed t L).erase x) = false :=
      Bool.eq_false_iff.mpr fun i => nd.not_mem_erase (seenMem i)
    change seenAt x (listed t L) = ((x == x) ^^ seenAt x ((listed t L).erase x)) at r
    rw [r,z,beq_self_eq_true];rfl
  rw [v] at y
  have j : seenAt x (unpaired t L) = true := by
    cases e : seenAt x (unpaired t L) <;> simp [e] at y ⊢
  exact List.mem_filter.mpr ⟨seenMem j,by simp [markEven,o]⟩
end MC.Dual
