import Model

namespace MC
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Signal i+32 is the XOR of pair i, in chronological order.
Source: mixcolumns-g88-d5-1faf9e53c1f0.json. -/
def schedule : List (Nat × Nat) := [
    (29,5), (25,9), (17,25), (17,1), (18,26), (30,6), (19,3), (7,15),
    (3,11), (20,28), (21,13), (26,2), (31,7), (22,6), (0,8), (28,12),
    (23,31), (29,13), (2,10), (24,0), (33,43), (34,18), (34,46), (36,40),
    (37,23), (37,49), (38,27), (38,44), (39,56), (39,40), (41,21), (41,48),
    (42,14), (43,59), (44,51), (45,14), (45,60), (46,16), (47,4), (48,68),
    (48,27), (48,16), (50,53), (50,61), (52,53), (55,72), (57,64), (58,75),
    (59,63), (61,4), (62,32), (65,11), (65,77), (66,9), (66,39), (67,30),
    (67,32), (69,44), (70,20), (70,72), (73,24), (73,86), (74,35), (74,36),
    (75,84), (80,81), (81,90), (82,42), (82,47), (85,35), (86,54), (86,89),
    (87,44), (87,64), (88,57), (90,49), (91,19), (92,69), (92,1), (94,52),
    (100,107), (102,85), (102,110), (104,68), (104,56), (107,62), (108,80), (110,33)]

def ports : List Nat := [
    103, 113, 111, 79, 98, 117, 106, 115, 93, 114, 76, 96, 97, 100, 105, 116,
    109, 119, 95, 77, 108, 99, 78, 71, 89, 101, 94, 83, 118, 112, 88, 60]

def trace88 := (replay schedule).getD ([],[])
def witness := trace88.1
def palette := wires witness

theorem replay_ok : replay schedule = some trace88 := by decide +kernel
theorem ports_ok : ports.map (fun i => (trace88.2[i]?).map Prod.fst) =
    outputs.map some := by decide +kernel
theorem depth_five : (trace88.2.map Prod.snd).max? = some 5 := by decide +kernel
theorem size88 : witness.length = 88 := by decide +kernel
theorem correct88 : Computes witness := by
  have hw : wellFormed witness = true := by decide +kernel
  have ho : outputs.all (wires witness).contains = true := by decide +kernel
  exact ⟨hw, fun o h => List.contains_iff_mem.mp (List.all_eq_true.mp ho o h)⟩

theorem upper88 : ∃ gs, Computes gs ∧ gs.length = 88 :=
  ⟨witness, correct88, size88⟩

#print axioms MC.upper88
end MC
