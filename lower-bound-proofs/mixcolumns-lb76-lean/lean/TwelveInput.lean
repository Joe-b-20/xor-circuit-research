import PriceThirtyFour

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable {F : List Gate}

/-- The twelve units of the restricted map keep their original bit positions. -/
def units12 := inputs.filter fun x => key x != 0
def rows20 := (outputs.map key).filter fun x => x != 0

def legal12 : List Gate → Bool
  | [] => true
  | g :: gs =>
    let available := gs.map val ++ units12
    available.contains g.1 && available.contains g.2 && legal12 gs

def computes12 (F : List Gate) : Prop :=
  legal12 F ∧ rows20 ⊆ F.map val ++ units12

def program34 : List Gate := [
    (0x00008080,0x00800000), (0x00008080,0x80000000), (0x80000080,0x00800000),
    (0x00808000,0x80000000), (0x88800808,0x00080808), (0x88008008,0x00808800),
    (0x88008008,0x00008080), (0x08088880,0x80080888), (0x08888800,0x00000808),
    (0x08888800,0x00800080), (0x00888800,0x08000000), (0x00808800,0x00080000),
    (0x00808000,0x00000800), (0x00080808,0x80000080), (0x00000808,0x00080000),
    (0x00000808,0x00008080), (0x00000800,0x00000008), (0x81800101,0x00010101),
    (0x81008001,0x00808100), (0x81008001,0x00008080), (0x01018180,0x80010181),
    (0x01818100,0x00000101), (0x01818100,0x00800080), (0x00818100,0x01000000),
    (0x00808100,0x00010000), (0x00808000,0x00000100), (0x00010101,0x80000080),
    (0x00000101,0x00010000), (0x00000101,0x00008080), (0x00000100,0x00000001),
    (0x00000080,0x80000000), (0x00008000,0x00800000), (0x00000080,0x00800000),
    (0x00000080,0x00008000)]

theorem dimensions : units12.length = 12 ∧ rows20.length = 20 ∧
    units12.eraseDups.length = 12 ∧ rows20.eraseDups.length = 20 ∧
    (rows20.all fun x => !(units12.contains x)) := by decide +kernel

theorem upper34 : computes12 program34 ∧ program34.length = 34 := by
  have cert : legal12 program34 ∧
      rows20.all (program34.map val ++ units12).contains ∧ program34.length = 34 := by
    decide +kernel
  exact ⟨⟨cert.1,fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp cert.2.1 _ m)⟩,cert.2.2⟩

private theorem incl (F : List Gate) : F.map val ++ units12 ⊆ wires0 F := by
  intro x m
  exact List.mem_append.mpr ((List.mem_append.mp m).imp_right fun h =>
    List.mem_cons_of_mem _ (List.mem_filter.mp h).1)

private theorem legal (h : legal12 F) : containsAll (0 :: inputs) F := by
  induction F with
  | nil => trivial
  | cons g gs ih =>
    simp only [legal12,Bool.and_eq_true,List.contains_iff_mem] at h
    exact ⟨incl _ h.1.1,incl _ h.1.2,ih h.2⟩

/-- Lift a circuit for the 20 nonzero restricted rows to a full MixColumns
    circuit. All extra XORs have a projected zero operand or result. -/
theorem extendTwelve {H : List Gate} (ok : Computes H) (s : computes12 F) :
    ∃ G, Computes G ∧ (G.filter charged).length ≤ F.length := by
  let U := F ++ H.map (part (~~~activeBits))
  obtain ⟨c,d⟩ := run (~~~activeBits) (by native_decide) ok.1
  have f (L : List Mask) (sub : L ⊆ outputs) :
      containsAll (0 :: inputs) (L.map finish ++ U) := by
    induction L with
    | nil => change containsAll (0 :: inputs) U; unfold U; exact splice (legal s.1) c
    | cons x L ih =>
      obtain ⟨h,t⟩ := List.cons_subset.mp sub
      have a : key x ∈ wires0 F := by
        by_cases k : key x = 0
        · exact List.mem_append_right _ (List.mem_cons.mpr (.inl k))
        exact incl _ (s.2 (List.mem_filter.mpr ⟨List.mem_map_of_mem h,bne_iff_ne.mpr k⟩))
      have inclU (z : Mask) (m : z ∈ wires0 F ∨ z ∈ wires0 (H.map (part (~~~activeBits)))) :
          z ∈ wires0 (L.map finish ++ U) := by
        simp only [wires0,U,List.map_append,List.mem_append] at m ⊢
        rcases m with (a|a)|(a|a)
        · exact .inl (.inr (.inl a))
        · exact .inr a
        · exact .inl (.inr (.inr a))
        exact .inr a
      exact ⟨inclU _ (.inl a),inclU _ (.inr (d _ (ok.2 _ h))),ih t⟩
  have o : outputs ⊆ wires0 (outputs.map finish ++ U) := by
    intro x h
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨finish x,List.mem_append_left _ (List.mem_map_of_mem h),done_val x⟩)
  obtain ⟨G,w,_,_,sub⟩ := Core.assembleSub (f outputs (List.Subset.refl _)) o
  have z := (sub.filter charged).length_le
  obtain ⟨a,b⟩ := clean H
  simp only [U,List.filter_append,a,b,List.nil_append,List.append_nil] at z
  exact ⟨G,w,Nat.le_trans z (List.length_filter_le ..)⟩

theorem lower34 (s : computes12 F) : 34 ≤ F.length := by
  obtain ⟨G,t,u⟩ := extendTwelve correct88 s
  have := overCost34 t
  omega

/-- Exact physical XOR complexity of the restricted 12-input, 20-output map. -/
theorem optimal34 :
    (∃ F, computes12 F ∧ F.length = 34) ∧ (∀ F, computes12 F → 34 ≤ F.length) :=
  ⟨⟨_,upper34⟩,fun _ h => lower34 h⟩

#print axioms upper34
#print axioms optimal34
end MC.Cut.Strip.Fold.Triad.Exterior
