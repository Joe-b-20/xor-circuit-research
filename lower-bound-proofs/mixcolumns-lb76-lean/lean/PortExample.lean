import PortExtra
namespace MC.Ports.Example
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2800000
set_option maxRecDepth 7800

/-- Proposed response masks in the same order as MC.witness. -/
def tags : Word := [
  0x00020000, 0x10000000, 0x00000020, 0x00008000, 0x00000080, 0x00000200, 0x00000002, 0x20000000,
  0x00000004, 0x00020200, 0x00010000, 0x10100000, 0x20000020, 0x00000040, 0x00004000, 0x00008080,
  0x00000001, 0x00000202, 0x02000000, 0x20002000, 0x00200000, 0x00000010, 0x00001000, 0x00000800,
  0x00040000, 0x04000004, 0x00000100, 0x00030200, 0x10100000, 0x20000030, 0x01000001, 0x40000040,
  0x0000c080, 0x00000303, 0x02000002, 0x00000800, 0x08000000, 0x20202000, 0x00001010, 0x10001000,
  0x00000008, 0x00400000, 0x00080800, 0x00000400, 0x00000808, 0x04040004, 0x00030300, 0x10180800,
  0x00800000, 0x30100030, 0x01010001, 0x00800080, 0x4000c0c0, 0x02000301, 0x08000800, 0x00404000,
  0x10001000, 0x20202020, 0x00001818, 0x80800080, 0x18001800, 0x00000008, 0x00400040, 0x80808080,
  0x00080800, 0x00000202, 0x04040404, 0x00000404, 0x02000301, 0x0404080c, 0x20400060, 0x009b1b00,
  0x10102030, 0x01010203, 0x4080c040, 0x1b009b80, 0x08000c04, 0x00604000, 0x30203020, 0x00081018,
  0x80801b9b, 0x18001808, 0x80c080c0, 0x000c0800, 0x06000004, 0x04040606, 0x00020404, 0x60202040]

def tag (g : Gate) := (tags[witness.idxOf g]?).getD 0

def rebuild : List Gate → Reverse.Vector
  | [] => Reverse.blank
  | g::G => bump g (tag g) ⊕ₘ rebuild G

theorem recordOf (F : List Gate) : Record F (rebuild F) (F.map tag) := by
  induction F with
  | nil => exact Record.nil
  | cons g G ih => exact Record.step g (tag g) ih

theorem run : Run false witness := by
  refine ⟨correct88.1,?_⟩
  intro x m
  rcases List.mem_append.mp m with u|u
  · exact List.mem_append.mpr (.inr u)
  exact correct88.2 _ u

theorem rebuildOK : rebuild witness = originKey false := by
  have h : (wires witness).all (fun z => rebuild witness z == originKey false z) := by native_decide
  funext z
  by_cases m : z ∈ wires witness
  · exact beq_iff_eq.mp (List.all_eq_true.mp h z m)
  rw [(recordOf witness).outside run.1 m,away (fun u => m (run.2 u))]

theorem record : Record witness (originKey false) tags := by
  have h : witness.map tag = tags := by native_decide
  rw [← h,← rebuildOK];exact recordOf _

private theorem freshFrom {F : List Gate} (a : (wires F).Nodup) : Fresh F := by
  induction F with
  | nil => trivial
  | cons g F ih => exact ⟨(List.nodup_cons.mp a).1,ih (List.nodup_cons.mp a).2⟩

theorem verified : Reads false witness tag := by
  have fr := freshFrom (F:=witness) (by native_decide)
  have h : tags = witness.map tag := by native_decide
  intro g m
  obtain ⟨f,u⟩ := pulse run.1 fr g
  have eq := lookup record (gatesND fr) (wiresND fr) (fun _ i => allWires run.1 i) tag h f u.2
  rw [if_pos m] at eq
  refine ⟨f,u,?_⟩
  intro x a
  rw [← eq,response (wiresND fr) a u.1,List.contains_iff_mem.mpr (run.2 a),Bool.true_and]

theorem totals :
    witness.map tag = tags ∧ sharedCost tags = 40 ∧ unseen tags = 0 ∧
    extraUses false witness tag = 20 ∧ lostCount false witness tag = 0 ∧
    (positions.map fun i => (cut (project i) witness tag).length) = [14,20,13,20,20,14,13,14] ∧
    (positions.map fun i => branchesAt (project i) false witness tag) = [10,12,9,12,12,10,9,10] := by
  native_decide

theorem sharp :
    Computes witness ∧ witness.length = 88 ∧ Reads false witness tag ∧
    sharedCost (witness.map tag) = 20 + extraUses false witness tag + 2*lostCount false witness tag := by
  obtain ⟨a,b,_,c,d,_⟩ := totals
  exact ⟨correct88,size88,verified,by rw [a,b,c,d]⟩
#print axioms MC.Ports.Example.sharp
end MC.Ports.Example
