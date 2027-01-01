import StripAll
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500

/-- This is a relaxation. Three additional masks are supplied to each of
groups 1 and 4. They are not free in an ordinary AES implementation. -/
def gift : Nat → Word
  | 1 => [0x8181, 0x810081, 0x81810000]
  | 4 => [0x888800, 0x88000088, 0x88008800]
  | _ => []

def firstStage : List Gate := [(0x80000000,0x808080),
    (0x800000,0x80000000),
    (0x80,0x808000),
    (0x8000,0x800000),
    (0x4000,0x400000),
    (0x40,0x40000000),
    (0x40,0x400000),
    (0x200000,0x20000000),
    (0x20,0x200000),
    (0x20,0x2000),
    (0x100000,0x10000000),
    (0x1000,0x10000000),
    (0x10,0x1000),
    (0x8,0x80000),
    (0x8,0x800),
    (0x4000000,0x40404),
    (0x40000,0x4000000),
    (0x4,0x40400),
    (0x400,0x40000),
    (0x200,0x20000),
    (0x2,0x2000000),
    (0x2,0x20000),
    (0x1,0x10000),
    (0x1,0x100)]

def privateGroups : Nat → List Gate
  | 0 => [(0x818001,0x80808180),
    (0x101,0x81800000),
    (0x1000000,0x818001),
    (0x80818180,0x81800000),
    (0x10000,0x80808180),
    (0x80800000,0x1000000),
    (0x100,0x80808080),
    (0x10001,0x808000)]
  | 1 => [(0x81810200,0x830083),
    (0x2000002,0x81810200),
    (0x830083,0x2008181),
    (0x20200,0x2008181),
    (0x2000000,0x8181),
    (0x20002,0x810081),
    (0x200,0x81810000)]
  | 2 => [(0x2040406,0x4060002),
    (0x4040404,0x20600),
    (0x4060002,0x20600),
    (0x400,0x20200),
    (0x4040000,0x20002),
    (0x40404,0x2000002)]
  | 3 => [(0x8c8408,0x84848c84),
    (0x808,0x8c840000),
    (0x8000000,0x8c8408),
    (0x848c8c84,0x8c840000),
    (0x80000,0x84848c84),
    (0x84840000,0x8000000),
    (0x4040000,0x80800000),
    (0x4040c04,0x80808080),
    (0x800,0x4040404),
    (0xc0408,0x808000),
    (0x80008,0x40400)]
  | 4 => [(0x1010,0x88100088),
    (0x888810,0x98009800),
    (0x10100000,0x888810),
    (0x88100088,0x98009800),
    (0x10001000,0x88008800),
    (0x100000,0x88000088),
    (0x10,0x888800)]
  | 5 => [(0x10201020,0x3010),
    (0x2020,0x30100000),
    (0x10201020,0x30100000),
    (0x20200000,0x3010),
    (0x2000,0x1010),
    (0x20000000,0x10100000),
    (0x200020,0x10001000)]
  | 6 => [(0x20204000,0x600060),
    (0x40000040,0x20204000),
    (0x600060,0x40002020),
    (0x404000,0x40002020),
    (0x40000000,0x2020),
    (0x400040,0x200020),
    (0x4000,0x20200000)]
  | 7 => [(0x408080c0,0x80c00040),
    (0x80808080,0x40c000),
    (0x80c00040,0x40c000),
    (0x8000,0x404000),
    (0x80800000,0x400040),
    (0x808080,0x40000040)]
  | _ => []

def Relaxed (G : List Gate) (Q : Nat → List Gate) (X : Nat → Word) : Prop :=
  containsAll inputs G ∧ (∀ x ∈ G.map val, Pure x) ∧
  ∀ j ∈ positions, (if dropHigh j then Permits (wires G) (X j) j else X j = wires G) ∧
    containsAll (X j) (Q j) ∧ primary (col j) ⊆ (Q j).map val ++ X j

theorem lowerRelaxed {G Q X} (u : Relaxed G Q X) : 83 ≤ G.length + count Q := by
  obtain ⟨w,h,b⟩ := u
  have p : ∀ x ∈ wires G, Pure x := fun _ m => (List.mem_append.mp m).elim (h _) (pureInputs _)
  have c := sum83 (wires G) (fun j => (Q j).length) (fun _ => 0) (by
    intro j s
    obtain ⟨a,d,e⟩ := b j s
    exact segment s p a d e)
  have v := Nat.le_trans (feesAt _) (prefixCost w h)
  unfold count
  omega

def withGift (j : Nat) : Word := gift j ++ wires firstStage

theorem exhibit :
    Relaxed firstStage privateGroups withGift ∧ firstStage.length + count privateGroups = 83 ∧
    (positions.map fun j => (gift j).length) = [0,3,0,0,3,0,0,0] := by
  have a : (firstStage.map val).all singleLane := by native_decide
  have b : positions.all (fun j => legal (withGift j) (privateGroups j) &&
      (primary (col j)).all (fun x => ((privateGroups j).map val ++ withGift j).contains x)) := by
    native_decide
  have d : positions.all (fun j => if dropHigh j then
      (gift j).all (fun x => (x &&& paidMask j) == 0) else gift j == []) := by native_decide
  refine ⟨⟨legalOK (by native_decide),fun x m => singleOK (List.all_eq_true.mp a x m),?_⟩,
    by native_decide⟩
  intro j h
  obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp b j h)
  refine ⟨?_,legalOK r,fun {x} m => List.contains_iff_mem.mp (List.all_eq_true.mp s x m)⟩
  have v := List.all_eq_true.mp d _ h
  split
  next u =>
    rw [if_pos u] at v
    intro x m
    rcases List.mem_append.mp m with w|w
    · exact .inr (beq_iff_eq.mp (List.all_eq_true.mp v _ w))
    exact .inl w
  next u =>
    rw [if_neg u] at v
    rw [withGift,beq_iff_eq.mp v,List.nil_append]

/-- No stronger uniform price bound is possible if the permitted extra
sources at these two groups can be supplied at no cost. -/
theorem relaxedOptimum :
    (∃ G Q X, Relaxed G Q X ∧ G.length + count Q = 83) ∧
    ∀ G Q X, Relaxed G Q X → 83 ≤ G.length + count Q :=
  ⟨⟨firstStage,privateGroups,withGift,exhibit.1,exhibit.2.1⟩,fun _ _ _ => lowerRelaxed⟩
#print axioms MC.Cut.Strip.relaxedOptimum
end MC.Cut.Strip
