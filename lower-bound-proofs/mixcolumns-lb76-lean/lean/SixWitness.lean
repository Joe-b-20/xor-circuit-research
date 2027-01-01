import SixData

/-! Certify short presentations in both orientations with six extra masks.
Formal coordinates are inputs 0..31, outputs 32..63, then six extra slots.
Each certificate gives an explicit combination for each of the 38
canonical kernel generators. No search procedure is used by these proofs. -/
namespace MC.Slots
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

abbrev Row := BitVec 70
abbrev Selector := BitVec 38

def selectXor {n k : Nat} (L : List (BitVec n)) (s : BitVec k) : BitVec n :=
  L.zipIdx.foldl (fun acc p => if s.getLsbD p.2 then acc ^^^ p.1 else acc) 0

def rowCost (r : Row) : Nat :=
  (List.range 70).foldl (fun c i =>
    if r.getLsbD i then c + (if i < 64 then 1 else 2) else c) 0

def canonical (v : Mask) (i : Nat) : Row :=
  (1#70 <<< (32+i)) ^^^ v.zeroExtend 70

def shortCertificate (t : Bool) (vs : List Mask) (rs : List Row)
    (cs : List Selector) : Bool :=
  let B := Sharing.core t
  let full := B ++ vs
  let goals := (full.drop 32).zipIdx.map (fun p => canonical p.1 p.2)
  decide (vs.length = 6 ∧ rs.length = 38 ∧ cs.length = 38 ∧ goals.length = 38) &&
  vs.all (fun v => v != 0 && !(Sharing.pairs B).contains v &&
    ((List.range 32).filter v.getLsbD).length % 2 == 0) &&
  decide vs.Nodup &&
  rs.all (fun r => decide (rowCost r ≤ 6) && selectXor full r == 0) &&
  cs.map (selectXor rs) == goals

theorem six_forward : shortCertificate false forwardValues forwardRows forwardProofs = true :=
  by decide +kernel

theorem six_transpose : shortCertificate true transposeValues transposeRows transposeProofs = true :=
  by decide +kernel

theorem six_exists (t : Bool) : ∃ vs rs cs, shortCertificate t vs rs cs = true := by
  cases t
  · exact ⟨_,_,_,six_forward⟩
  · exact ⟨_,_,_,six_transpose⟩

#print axioms MC.Slots.six_exists
end MC.Slots
