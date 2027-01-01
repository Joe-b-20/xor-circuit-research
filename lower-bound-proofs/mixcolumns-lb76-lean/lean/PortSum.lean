import PortPair
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask}
def unseen (U : Word) := (U.filter (fun z => hits positions z == 0)).length
def branchCost (t : Bool) (F : List Gate) (tag : Gate → Mask) (i : Nat) :=
  branchesAt (project i) t F tag - 8 + excess (project i) t F tag
def extraUses (t : Bool) (F : List Gate) (tag : Gate → Mask) :=
  (positions.map (branchCost t F tag)).sum
def lossAt (t : Bool) (F : List Gate) (tag : Gate → Mask) (i : Nat) :=
  losses (project i) t F tag
def lostCount (t : Bool) (F : List Gate) (tag : Gate → Mask) :=
  (positions.map (lossAt t F tag)).sum

private theorem totalHits (U : Word) :
    U.length + sharedCost U = (U.map (hits positions)).sum + unseen U := by
  unfold sharedCost unseen beyond
  induction U with
  | nil => rfl
  | cons z U ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.filter_cons,beq_iff_eq]
    split <;> (try rw [List.length_cons]) <;> omega

theorem aggregate (p : Duality t F T U) (eq : U = F.map tag) :
    additiveCost T = extraUses t F tag + 2*lostCount t F tag := by
  unfold additiveCost extraUses lostCount
  suffices ∀ I : List Nat, (∀ i ∈ I, i < 8) →
      (I.map (tallyAt T)).sum = (I.map (branchCost t F tag)).sum + 2*(I.map (lossAt t F tag)).sum
    from this positions (fun _ m => List.mem_range.mp m)
  intro I
  induction I with
  | nil => intro _;rfl
  | cons i I ih =>
    intro h
    have a := (account p eq (h i List.mem_cons_self)).2.2
    have b := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,b,← a]
    simp only [priceAt,branchCost,lossAt];omega

theorem identity (p : Duality t F T U) (eq : U = F.map tag) :
    F.length + sharedCost U = 108 + extraUses t F tag + 2*lostCount t F tag + unseen U := by
  have a := totalHits U
  rw [total p,aggregate p eq] at a
  have n : U.length = F.length := by rw [eq,List.length_map]
  omega

theorem cost88 (p : Duality t F T U) (eq : U = F.map tag) :
    88 ≤ F.length ↔ sharedCost U ≤ 20 + extraUses t F tag + 2*lostCount t F tag + unseen U := by
  have := identity p eq;omega

abbrev Request := Nat × Nat × Word
def ends (q : Request) := [q.1,q.2.1]
def charge (q : Request) := q.2.2.length
def RequestOK (t : Bool) (F : List Gate) (tag : Gate → Mask) (q : Request) :=
  let i := q.1
  let j := q.2.1
  let D := q.2.2
  D ⊆ active F tag i ∧ D ⊆ active F tag j ∧
    IndependentAt (~~~(basisMask t i &&& basisMask t j)) D

def Schedule (t : Bool) (F : List Gate) (tag : Gate → Mask) (Q : List Request) :=
  (Q.flatMap ends).Nodup ∧ (Q.flatMap ends) ⊆ positions ∧
  ∀ q ∈ Q, RequestOK t F tag q

theorem batch (p : Duality t F T U) (eq : U = F.map tag) (Q : List Request)
    (m : Schedule t F tag Q) :
    (Q.map charge).sum ≤ lostCount t F tag := by
  apply Nat.le_trans _ (Demand.subCost m.1 m.2.1 (lossAt t F tag))
  obtain ⟨d,a,b⟩ := m
  clear d
  induction Q with
  | nil => exact Nat.le_refl _
  | cons q Q ih =>
    rw [List.flatMap_cons] at a ⊢
    have l : ends q ⊆ positions := fun _ h => a (List.mem_append.mpr (.inl h))
    have v : Q.flatMap ends ⊆ positions := fun _ h => a (List.mem_append.mpr (.inr h))
    have r := List.mem_range.mp (l (show q.1 ∈ ends q by simp [ends]))
    have s := List.mem_range.mp (l (show q.2.1 ∈ ends q by simp [ends]))
    have d := b q List.mem_cons_self
    have e := rankPair p eq r s d.1 d.2.1 d.2.2
    have u := ih v (fun y z => b y (List.mem_cons_of_mem _ z))
    simp only [ends,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,charge,lossAt] at *
    omega

theorem global (p : Duality t F T U) (eq : U = F.map tag) (Q : List Request)
    (m : Schedule t F tag Q) :
    108 + extraUses t F tag + 2*(Q.map charge).sum + unseen U ≤ F.length + sharedCost U := by
  have := batch p eq Q m;rw [identity p eq];omega
#print axioms MC.Ports.global
#print axioms MC.Ports.cost88
end MC.Ports
