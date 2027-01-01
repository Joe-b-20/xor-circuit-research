import UnionSites
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {i : Nat} {h k : Mask}

def base : Word := [0,1,0x100,0x101,0x10000,0x10001,0x10100,0x10101,0x1000000,0x1000001,
   0x1000100,0x1000101,0x1010000,0x1010001,0x1010100,0x1010101]
def window (i : Nat) := base.map fun (x : Mask) => x <<< i
theorem baseCovers (z : Mask) : z &&& 0x01010101 ∈ base := by
  simp only [base,List.mem_cons,List.not_mem_nil]
  bv_decide

theorem covers (z : Mask) (i : Nat) : (project i).key z ∈ window i := by
  have e : (((z >>> i) &&& 0x01010101#32) <<< i) = (z &&& stripe i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and,stripe,BitVec.getLsbD_shiftLeft]
    by_cases a : j < i
    · simp [a]
    have h : i + (j-i) = j := by omega
    simp [a,h,hj]
  exact List.mem_map.mpr ⟨_,baseCovers (z >>> i),e⟩

def localTo (t : Bool) (i : Nat) (L : Packet) :=
  L.all fun A => A.all fun x => inputs.contains x || (stripe i).getLsbD ((cachedRows t).idxOf x)

theorem same (z : Mask) {L : Packet} (l : localTo t i L) {A : Word} (m : A ∈ L) :
    signal t A ((project i).key z) = signal t A z := by
  have a := List.all_eq_true.mp l _ m
  clear l m
  induction A with
  | nil => rfl
  | cons x A ih =>
    have b := List.all_eq_true.mp a x List.mem_cons_self
    have e : Dual.read t ((project i).key z) x = Dual.read t z x := by
      simp only [Dual.read,project,BitVec.getLsbD_and]
      by_cases u : x ∈ inputs
      · simp [u]
      have s := (Bool.or_eq_true_iff.mp b).resolve_left (by simp [u])
      simp [s]
    simp only [signal,parity,List.foldr_cons] at *
    rw [e,ih (List.all_eq_true.mpr fun y j => List.all_eq_true.mp a y (List.mem_cons_of_mem _ j))]

theorem up (z : Mask) {L : Packet} (l : localTo t i L)
    (v : responds t L ((project i).key z)) : responds t L z := by
  obtain ⟨A,a,q⟩ := List.any_eq_true.mp v
  obtain ⟨B,b,r⟩ := List.any_eq_true.mp q
  rw [test2,same z l a,same z l b] at r
  exact List.any_eq_true.mpr ⟨A,a,List.any_eq_true.mpr ⟨B,b,r⟩⟩

def filledAt (t : Bool) (P : Duo) :=
  let i := loc t P
  localTo t i P.1.2 && localTo t i P.2.2 &&
    (window i).all fun z => z == 0 || responds t P.1.2 z || responds t P.2.2 z

theorem filledAll (t : Bool) : (pool t).all (filledAt t) := by cases t <;> native_decide

end MC.Footprint
