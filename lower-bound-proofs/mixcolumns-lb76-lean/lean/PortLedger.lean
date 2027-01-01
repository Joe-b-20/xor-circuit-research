import PortFirst
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2300000
set_option maxRecDepth 6300
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask}
variable {α : Type} [DecidableEq α]

def lost (C : Code α) (A : Board) (x : Mask) :=
  !C.lit (vector A x) && (tickets C A).contains x
def overflow (C : Code α) (A : Board) (x : Mask) := (tickets C A).count x - 2

theorem partition (C : Code α) (A : Board) (W : Word) :
    (W.map (tickets C A).count).sum =
      (W.filter (C.lit ∘ vector A)).length + (W.filter (bulk C A)).length +
      2*(W.filter (lost C A)).length + (W.map (overflow C A)).sum := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    obtain ⟨a,b⟩ := single C A x
    have e : (tickets C A).contains x = decide (0 < (tickets C A).count x) := by
      apply Bool.eq_iff_iff.mpr;simp [List.count_pos_iff]
    have l : (tickets C A).count x = 0 → C.lit (vector A x) = false := by
      intro u;simp [Code.lit,a u]
    have j : (tickets C A).count x = 1 → C.lit (vector A x) = true :=
      fun q => decide_eq_true (b q).1
    rw [List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons,List.filter_cons,
        List.map_cons,List.sum_cons]
    simp only [Function.comp_apply,bulk,lost,e,overflow] at ih ⊢
    by_cases k : C.lit (vector A x) = true
    · have q : 0 < (tickets C A).count x := by
        apply Nat.lt_of_not_ge; intro h
        exact Bool.false_ne_true ((l (by omega)).symm.trans k)
      by_cases w : 2 ≤ (tickets C A).count x <;> simp [k,w] <;> omega
    have r : (tickets C A).count x ≠ 1 := fun c => k (j c)
    by_cases u : 0 < (tickets C A).count x <;> simp [k,u] <;> omega

def branchesAt (C : Code α) (t : Bool) (F : List Gate) (tag : Gate → Mask) :=
  ((wires F).filter (bulk C (demand t F tag))).length
def losses (C : Code α) (t : Bool) (F : List Gate) (tag : Gate → Mask) :=
  ((wires F).filter (lost C (demand t F tag))).length
def excess (C : Code α) (t : Bool) (F : List Gate) (tag : Gate → Mask) :=
  ((wires F).map (overflow C (demand t F tag))).sum

/-- Count every selected use, including the output ports, exactly once.
The wire categories are based on the number of uses and the XOR of their tags. -/
theorem ledger (C : Code α) (p : Duality t F T U) (eq : U = F.map tag) :
    mass (!t) T C.lit + C.ins = C.outs (!t) + branchesAt C t F tag +
      2*losses C t F tag + excess C t F tag := by
  have q := tally (wiresND p.fr) (ticketsInside C p tag) (fun _ => true)
  rw [List.filter_eq_self.mpr (by simp),List.filter_eq_self.mpr (by simp)] at q
  rw [ticketCost,partition,← balanced p eq,supplyCost C t p.fr] at q
  rw [p.bill,eq]
  unfold branchesAt losses excess
  omega

theorem joined (C : Code α) (p : Duality t F T U) (eq : U = F.map tag) :
    2*C.erased T + C.mixed T =
      branchesAt C t F tag + 2*losses C t F tag + excess C t F tag := by
  have := ledger C p eq
  have := C.ledger p
  omega

theorem bound (C : Code α) (p : Duality t F T U) (eq : U = F.map tag)
    {W : List α} (w : C.New (!t) W) :
    C.outs (!t) + W.length + 2*losses C t F tag + excess C t F tag ≤
      mass (!t) T C.lit + C.ins := by
  rw [ledger C p eq]
  have : W.length ≤ branchesAt C t F tag := branches C p eq w
  omega
#print axioms MC.Ports.bound
end MC.Ports
