import PeelMask
import Independence

namespace MC.Peel
open MC.Footprint MC.Innovations
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def rows (i : Nat) := [row i, row (i+8), row (i+16), row (i+24)]
def before (i : Nat) := rows (i+2) ++ (rows i).take 3 ++
  if i = 2 ∨ i = 3 then (rows (i+1)).take 3 else []
def triple (i : Nat) := pair i ||| stripe (i+2)
def cases5 : List Nat := [0,1,2,3,5]
def lastStripe (i : Nat) := (i+3)%8

private def test (i : Nat) : Bool :=
  let A := pair i
  let B := stripe (i+2)
  let C := stripe (lastStripe i)
  let U := before i
  let T := rows (lastStripe i)
  [0,1,2,3,4,5,6].contains i &&
  inputs.all (fun y => decide (y &&& A ≠ 0 → outside A y = 0)) &&
  decide (A &&& C = 0) && inputs.all (fun y => decide (y &&& B ≠ 0 → y &&& C = 0)) &&
  U.all outputs.contains && U.all (fun y => decide (y &&& A ≠ 0 ∧ y &&& C = 0)) &&
  independent (U.map (outside A)) &&
  T.all outputs.contains && decide (T.map (Fringe.key B)).Nodup &&
  T.all (fun y => decide (y &&& A = 0 ∧ y &&& B ≠ 0 ∧ y &&& B ∉ inputs.map (Fringe.key B))) &&
  independent (T.map (projection C))

private theorem check5 : cases5.all test = true := by native_decide

/-- Neither cancellations nor repeated wires are excluded, at any depth. -/
theorem triples {F : List Gate} (p : Computes F) (i : Nat) (m : i ∈ cases5) :
    26 + (before i).length ≤ (F.filter (active (triple i))).length := by
  have tbl := List.all_eq_true.mp check5 i m
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq,
    and_assoc] at tbl
  obtain ⟨s,a,b,c,d,e,f,g,h,j,k⟩ := tbl
  have w := countTwo (U:=before i) (T:=rows (lastStripe i)) p a b c
    (fun {_} q => d _ q) e (nodup f) (fun {_} q => g _ q) h j (nodup k)
  have := first18 p s
  rw [show (rows (lastStripe i)).length = 4 from rfl] at w
  unfold triple; omega

theorem triple36 {F : List Gate} (ok : Computes F) :
    36 ≤ (F.filter (active (triple 3))).length := triples ok 3 (by decide)

theorem allFive {F : List Gate} (ok : Computes F) :
    33 ≤ (F.filter (active (triple 0))).length ∧
    33 ≤ (F.filter (active (triple 1))).length ∧
    36 ≤ (F.filter (active (triple 2))).length ∧
    36 ≤ (F.filter (active (triple 3))).length ∧
    33 ≤ (F.filter (active (triple 5))).length :=
  ⟨triples ok 0 (by decide),triples ok 1 (by decide),triples ok 2 (by decide),
    triple36 ok,triples ok 5 (by decide)⟩

#print axioms allFive
end MC.Peel
