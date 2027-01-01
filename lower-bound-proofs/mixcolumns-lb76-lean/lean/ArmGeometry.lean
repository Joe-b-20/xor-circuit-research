import ArmCapacity
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 150000
set_option maxRecDepth 6400
variable {F T : List Gate} {t : Bool} {U : Word} {e a : Int} {i : Nat}

def four (i : Nat) := (List.range 4).map fun j => unit (8*j+i)
def plane (i : Nat) : Board := (List.range 4).flatMap fun j =>
  let k := 8*j+i
  [(unit k,(rows true)[k]!),((rows false)[k]!,unit k)]
def lane (t : Bool) (i : Nat) := if t then Reverse.side (plane i) else primary (plane i)

theorem valid : ∀ i ∈ List.range 8,
    (four i).Nodup ∧ (four i).length = 4 ∧ (∀ t, four i ⊆ core t) ∧
    (plane i).Nodup ∧ (plane i).length = 8 ∧ plane i ⊆ boundaryPairs := by native_decide

def price (t : Bool) (i n j : Nat) := (if j = i then n else 0) +
  (if j = nextSite t i then 3 else 0)

/-- Computed only from the matrix. Each full triple family uses at least
two inputs in its own plane, six boundary signals there, and three inputs
in its preceding plane. -/
theorem geometry (t : Bool) : ∀ r ∈ fullRows (core t), ∀ i ∈ List.range 8,
    price t i 2 (place t r.2) ≤ uses (four i) r.2 ∧
    price t i 6 (place t r.2) = uses (lane t i) r.2 := by
  cases t <;> native_decide

