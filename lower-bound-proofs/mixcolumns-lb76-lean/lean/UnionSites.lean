import UnionTight
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2500000
set_option maxRecDepth 6600
variable {F T : List Gate} {t : Bool} {U : Word} {i : Nat}

def stripe (i : Nat) := 0x01010101#32 <<< i
def project (i : Nat) : Code Mask where
  key := fun x => x &&& stripe i
  blank := 0
  cancel := by
    intro x y;generalize stripe i = z;bv_decide

def basePattern : Word := [0x101,0x10100,0x10101,0x1000001,0x1000101,0x1010000,0x1010001,0x1010100]
def patterns (i : Nat) : Word := basePattern.map fun (x : Mask) => x <<< i
def floorAt (t : Bool) (i : Nat) : Nat :=
  if (sites t).contains i then 12 else if t then 24 else 16

theorem matrix (t : Bool) : ∀ i ∈ List.range 8,
    (project i).ins = 4 ∧ (project i).outs (!t) + 4 = floorAt t i ∧
    (patterns i).length = 8 ∧ (patterns i).Nodup ∧
    (patterns i).all (fun z => ((rows (!t)).map (project i).key).contains z &&
      z != 0 && !(inputs.map (project i).key).contains z) = true := by
  cases t <;> native_decide

theorem freshPatterns (t : Bool) (hi : i < 8) : (project i).New (!t) (patterns i)  := by
  obtain ⟨a,b⟩ := (matrix t i (List.mem_range.mpr hi)).2.2.2
  have good (x) (m : x ∈ patterns i) := List.all_eq_true.mp b _ m
  refine ⟨a,?_,?_,?_⟩
  · intro z m
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (good z m)).1).1
  · intro v
    exact (bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (good _ v)).1).2) rfl
  intro z m
  intro h;have g := (Bool.and_eq_true_iff.mp (good z m)).2;rw [List.contains_iff_mem.mpr h] at g;contradiction

theorem stripePrice (p : Duality t F T U) (hi : i < 8) :
    let C := project i
    8 ≤ C.mixed T ∧
    mass (!t) T C.lit = floorAt t i + 2*C.erased T + (C.mixed T - 8) := by
  have w := freshPatterns t hi
  obtain ⟨a,b,c,_⟩ := matrix t i (List.mem_range.mpr hi)
  have n := (project i).need p.dual w
  have m := (project i).ledger p
  dsimp only
  omega

theorem stripeExtra (p : Duality t F T U) (hi : i < 8) (D : Word)
    (nd : (D ++ patterns i).Nodup) (v : ∀ z ∈ D, z ∈ (wires T).map (project i).key ∧
      z ≠ (project i).blank ∧ z ∉ inputs.map (project i).key) :
    floorAt t i + 2*(project i).erased T + D.length ≤ mass (!t) T (project i).lit := by
  have e := (project i).extra p (freshPatterns t hi) nd v
  obtain ⟨a,b,c,_⟩ := matrix t i (List.mem_range.mpr hi)
  omega

theorem stripeExact (p : Duality t F T U) (hi : i < 8)
    (m : mass (!t) T (project i).lit ≤ floorAt t i) :
    (project i).Exact T (patterns i) := by
  apply Code.equality _ p (freshPatterns t hi)
  obtain ⟨a,b,c,_⟩ := matrix t i (List.mem_range.mpr hi)
  omega
#print axioms MC.Footprint.stripePrice
#print axioms MC.Footprint.stripeExact
end MC.Footprint
