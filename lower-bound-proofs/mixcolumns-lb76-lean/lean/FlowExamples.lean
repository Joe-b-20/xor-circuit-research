import FlowCheck
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

def mend (k : Nat) (patch : List Gate) : List Gate :=
  let L := witness.reverse
  (L.take k ++ patch ++ L.drop (k+1)).reverse

structure Trial where
  F : List Gate
  edits : List (Nat × Mask × Mask)
  physical : Nat
  routed : Nat
  repeats : Nat
  original : Nat
  removed : Nat

def trialInk (q : Trial) (i : Nat) (x : Mask) : Mask :=
  match q.edits.find? (fun e => e.1 == i && e.2.1 == x) with
  | some e => e.2.2
  | none => x

def trials : List Trial := [
  ⟨mend 40 [(0x10100000,0x8000000), (0x90900000,0x18100000)],[
    (3,0x18100000,0x8000000), (3,0x90900000,0x80800000), (4,0x18100000,0x8000000)],
    89,92,3,26,4⟩,
  ⟨mend 35 [(0x202000,0x400040), (0x206000,0x602040)],[
    (6,0x602040,0x0), (7,0x206000,0x0), (7,0x602040,0x0)],
    89,93,4,24,7⟩,
  ⟨mend 40 [(0x40c08080,0x8000000), (0xc0408080,0x48c08080)],[
    (3,0x40800040,0x0), (3,0x408080c0,0x0), (3,0x40c08080,0x0), (3,0x48c08080,0x8000000), (3,0xc0408080,0x80800000), (4,0x40800040,0x0), (4,0x408080c0,0x0), (4,0x40c08080,0x0), (4,0x48c08080,0x8000000), (4,0xc0408080,0x80800000)],
    89,93,4,26,5⟩,
  ⟨mend 41 [(0x40c08080,0x10000), (0xc0408080,0x40c18080)],[
    (0,0x40800040,0x0), (0,0x408080c0,0x0), (0,0x40c08080,0x0), (0,0x40c18080,0x10000), (0,0xc0408080,0x80800000), (1,0x40800040,0x0), (1,0x408080c0,0x0), (1,0x40c08080,0x0), (1,0x40c18080,0x10000), (1,0xc0408080,0x80800000)],
    89,93,4,26,5⟩,
  ⟨mend 69 [(0x2060404,0x81000281), (0x2040406,0x83060685)],[
    (1,0x2040406,0x20002), (1,0x2060000,0x0), (1,0x2060404,0x0), (1,0x83060685,0x81000281)],
    89,92,3,26,4⟩,
  ⟨mend 75 [(0x8898,0x20002000), (0x10109888,0x2000a898)],[
    (5,0x8888,0x0), (5,0x8898,0x0), (5,0x10109888,0x10101010), (5,0x2000a898,0x20002000)],
    89,92,3,26,4⟩,
  ⟨Zones.growth,[
    (3,0x10100000,0x8000000), (3,0x18100000,0x0), (3,0x98100000,0x0), (3,0x98900000,0x80800000), (4,0x18100000,0x0), (4,0x98100000,0x0), (4,0x98900000,0x80800000), (4,0x8000000,0x10100000)],
    91,95,4,26,7⟩]

def exam (q : Trial) :=
  let F := q.F
  let f := trialInk q
  Lens.test F && F.length == q.physical && (F.map (unitsAt F)).sum == q.routed &&
  (F.map fun g => unitsAt F g - 1).sum == q.repeats && kept F == q.original &&
  checks F witness f && observed F witness f == 62 && q.original + 62 + q.removed == q.routed

def verified (q : Trial) :=
  let F := q.F
  let f := trialInk q
  Valid F ∧ F.length = q.physical ∧ routedCost F = q.routed ∧ Routes.repeats F = q.repeats ∧
  kept F = q.original ∧ kept witness = 26 ∧ WithBase F witness whole f ∧
  Lens.saving F (tax F witness f) = q.removed ∧ Bundle.Valid (build F witness f) ∧
  Bundle.totalCost (build F witness f) = 88

theorem inspected (q : Trial) (s : exam q) : verified q := by
  simp only [exam,Bool.and_eq_true,beq_iff_eq] at s
  obtain ⟨⟨⟨⟨⟨⟨⟨w,l⟩,c⟩,r⟩,h⟩,v⟩,b⟩,e⟩ := s
  obtain ⟨p,a⟩ := Lens.sound w
  rw [equalUnits a,Routes.recount] at c
  change routedCost q.F = q.routed at c
  rw [equalUnits a] at r
  have m := good a v
  have u := correct (H:=witness) (f:=trialInk q) a
  have t : kept witness = 26 := by native_decide
  refine ⟨p,l,c,r,h,t,m,?_,baseOK p validWitness.ok.1 validWitness.fr m,?_⟩
  · rw [h,b,c] at u
    exact Nat.add_left_cancel (u.trans e.symm)
  rw [realized a,t,b]

theorem seven : trials.length = 7 ∧ ∀ q ∈ trials, verified q := by
  have z : trials.all exam := by native_decide
  exact ⟨by native_decide,fun q m => inspected q (List.all_eq_true.mp z q m)⟩
#print axioms seven

end
end MC.Cut.Strip.Flow
