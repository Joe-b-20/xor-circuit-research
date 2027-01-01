import QuietMap

namespace MC.QuietMap
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

/-- The dedicated 34-gate schedule for the twelve rows uses only the
    twenty input coordinates in columns. Listed newest first. -/
def witness : List Gate := [
  (0x10202020,0x00000010),  (0x20203000,0x00000010),  (0x20300000,0x10202020),
  (0x00001020,0x20300000),  (0x20202020,0x00001020),  (0x00606040,0x20202020),
  (0x60604000,0x20202020),  (0x00000040,0x60204000),  (0x00400000,0x60204000),
  (0x40000000,0x00602040),  (0x00004000,0x00602040),  (0x40004000,0x20200000),
  (0x00100000,0x20200000),  (0x20000000,0x00202020),  (0x10000000,0x00202020),
  (0x00602000,0x00000040),  (0x00004000,0x40000000),  (0x00202000,0x00400000),
  (0x00202000,0x00000020),  (0x00001000,0x00000020),  (0x00200000,0x20000000),
  (0x00002000,0x00200000),  (0x00060004,0x04000200),  (0x00040402,0x04000200),
  (0x06000400,0x00020004),  (0x00040000,0x00020004),  (0x00040006,0x02000400),
  (0x04000000,0x02000400),  (0x00000400,0x00040002),  (0x00000004,0x00040002),
  (0x00020000,0x00000004),  (0x02000000,0x00000400),  (0x00000002,0x00040000),
  (0x00000200,0x04000000)]

theorem upper34 : wellFormed witness ∧ targets ⊆ wires witness ∧ witness.length = 34 := by
  have h : wellFormed witness ∧ targets.all (wires witness).contains ∧ witness.length = 34 := by
    decide +kernel
  exact ⟨h.1,fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp h.2.1 _ m),h.2.2⟩

theorem exact34 :
    (∀ F : List Gate, wellFormed F → targets ⊆ wires F → 34 ≤ F.length) ∧
    ∃ F : List Gate, wellFormed F ∧ targets ⊆ wires F ∧ F.length = 34 :=
  ⟨fun _ w t => lower34 w t, witness,upper34⟩

end MC.QuietMap
