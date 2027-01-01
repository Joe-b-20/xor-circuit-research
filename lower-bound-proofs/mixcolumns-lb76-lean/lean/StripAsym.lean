import StripJoint
import StripBonus
namespace MC.Cut.Strip.Back
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Cut.Strip.Kind
set_option maxHeartbeats 2700000
set_option maxRecDepth 7800

def Single (p : Nat) (G : List Gate) (Q : Nat → List Gate) (X : Nat → Word) :=
  Relaxed G Q X ∧ ∀ j ∈ positions, j ≠ p → X j = wires G

theorem lowerSingle {p G Q X} (s : p = 1 ∨ p = 4) (u : Single p G Q X) :
    87 ≤ G.length + count Q := by
  obtain ⟨⟨w,h,b⟩,o⟩ := u
  have t : ∀ x ∈ wires G, Pure x := fun _ m => (List.mem_append.mp m).elim (h _) (pureInputs _)
  have z : 87 ≤ total (wires G) + count Q := by
    apply price87 (W:=fun i => book i (wires G)) (q:=fun i => (Q i).length) s
    · have m : p ∈ positions := by rcases s with rfl|rfl <;> decide
      obtain ⟨k,y,g⟩ := b p m
      have v := segment m t k y g
      have a : dropHigh p := by rcases s with rfl|rfl <;> decide
      have d : freePos (prev p) := by rcases s with rfl|rfl <;> decide
      rw [billAt,if_pos a,feeAt,if_pos a,if_pos d,(budgets _).2.2.1] at v
      omega
    intro i m n
    obtain ⟨_,y,g⟩ := b i m
    rw [o i m n] at y g
    exact pack m t y g (Nat.le_refl _)
  have l := prefixCost w h;omega

def raw1 : List Gate := [(0x8000,0x80000000),
    (0x8000,0x800000),
    (0x80,0x80000000),
    (0x4000,0x40000000),
    (0x40,0x40000000),
    (0x40,0x400000),
    (0x20000000,0x202020),
    (0x2000,0x20000000),
    (0x20,0x202000),
    (0x2000,0x200000),
    (0x10000000,0x101010),
    (0x100000,0x1010),
    (0x10,0x10000000),
    (0x10,0x1000),
    (0x800,0x8000000),
    (0x800,0x80000),
    (0x8,0x8000000),
    (0x400,0x4000000),
    (0x400,0x40000),
    (0x4,0x40000),
    (0x200,0x2020002),
    (0x2000000,0x20002),
    (0x200,0x20000),
    (0x2,0x20000),
    (0x1,0x1010000),
    (0x10000,0x1000000),
    (0x1,0x10100),
    (0x100,0x10000)]
def groups1 : Nat → List Gate
  | 0 => [(0x10101,0x80000080),
    (0x1818001,0x80018100),
    (0x81000080,0x80018100),
    (0x1000000,0x80000080),
    (0x10100,0x80008000),
    (0x1010001,0x808000)]
  | 1 => [(0x2020202,0x83000081),
    (0x2838102,0x81028300),
    (0x83000081,0x81028300),
    (0x20200,0x81008100),
    (0x2000000,0x81000081),
    (0x2020002,0x818100)]
  | 2 => [(0x4000400,0x6040006),
    (0x6040006,0x60402),
    (0x4020200,0x60402),
    (0x40400,0x20002),
    (0x2020202,0x4060204),
    (0x40004,0x4020200),
    (0x4000000,0x20200)]
  | 3 => [(0x8c8c0008,0x8840884),
    (0x80800,0x8c8c0008),
    (0x8c8400,0x8840884),
    (0x8040884,0x800000),
    (0x8040804,0x80),
    (0x8000800,0x40004),
    (0x84008400,0x88c8408),
    (0x4000400,0x80008000),
    (0x8000008,0x8c8400),
    (0xc0400,0x808000),
    (0x80000,0x40400)]
  | 4 => [(0x889800,0x98008810),
    (0x10101010,0x889800),
    (0x88101098,0x98008810),
    (0x18000810,0x80008000),
    (0x10000010,0x8000800),
    (0x8101018,0x80000080),
    (0x101010,0x8000008),
    (0x81800,0x808000),
    (0x1000,0x80800)]
  | 5 => [(0x30103010,0x1030),
    (0x10202030,0x30103010),
    (0x20202020,0x1030),
    (0x20,0x1010),
    (0x20002000,0x10101010),
    (0x202020,0x10000010)]
  | 6 => [(0x206000,0x60002040),
    (0x40004000,0x606040),
    (0x20404060,0x60002040),
    (0x40000040,0x20002000),
    (0x20202020,0x606040),
    (0x400040,0x206000),
    (0x4000,0x202000)]
  | 7 => [(0x400000c0,0x80408040),
    (0x80408040,0x80c0c0),
    (0x80000080,0x80c0c0),
    (0x40004000,0x408080c0),
    (0x80008000,0x400040),
    (0x808000,0x400000c0),
    (0x80,0x40000040)]
  | _ => []

def extras1 : Word := [0x818100, 0x81000081, 0x81008100]
def sources1 (j : Nat) := (if j = 1 then extras1 else []) ++ wires raw1

theorem example1 : Single 1 raw1 groups1 sources1 ∧ raw1.length + count groups1 = 87 ∧
    extras1.length = 3 := by
  have a : (raw1.map val).all singleLane := by native_decide
  have b : positions.all (fun j => legal (sources1 j) (groups1 j) &&
      (primary (col j)).all (fun x => ((groups1 j).map val ++ sources1 j).contains x)) := by
    native_decide
  have d : extras1.all (fun x => (x &&& paidMask 1) == 0) := by native_decide
  have l : ∀ j ∈ positions, j ≠ 1 → sources1 j = wires raw1 :=
    fun _ _ n => by simp [sources1,n]
  refine ⟨⟨⟨legalOK (by native_decide),fun x m => singleOK (List.all_eq_true.mp a x m),?_⟩,l⟩,
    by native_decide⟩
  intro j h
  obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp b j h)
  refine ⟨?_,legalOK r,fun {x} m => List.contains_iff_mem.mp (List.all_eq_true.mp s x m)⟩
  by_cases e : j = 1
  · subst j
    rw [if_pos (by decide : dropHigh 1)]
    intro x m
    rw [sources1,if_pos rfl] at m
    rcases List.mem_append.mp m with w|w
    · exact .inr (beq_iff_eq.mp (List.all_eq_true.mp d _ w))
    exact .inl w
  rw [l j h e];split
  · exact fun _ m => .inl m
  rfl

def raw4 : List Gate := [(0x800000,0x80008080),
    (0x800000,0x80000000),
    (0x8000,0x80000080),
    (0x80,0x80000000),
    (0x400000,0x40000000),
    (0x40,0x400000),
    (0x40,0x4000),
    (0x20,0x20202000),
    (0x20000000,0x202000),
    (0x2000,0x200000),
    (0x20,0x200000),
    (0x100000,0x10001010),
    (0x10000000,0x1010),
    (0x1000,0x100000),
    (0x10,0x1000),
    (0x800,0x8000008),
    (0x800,0x80008),
    (0x8,0x8000000),
    (0x8,0x80000),
    (0x40000,0x4000404),
    (0x40000,0x4000000),
    (0x400,0x4000004),
    (0x4,0x4000000),
    (0x20000,0x2000000),
    (0x2,0x20000),
    (0x2,0x200),
    (0x10000,0x1000101),
    (0x100,0x1000001),
    (0x1,0x1000000),
    (0x1,0x10000)]
def groups4 : Nat → List Gate
  | 0 => [(0x1010101,0x81000080),
    (0x81000080,0x80818081),
    (0x81800101,0x80818081),
    (0x10001,0x80808080),
    (0x1000101,0x80800000),
    (0x1000000,0x80000080)]
  | 1 => [(0x2020000,0x83000283),
    (0x83000081,0x81838183),
    (0x83810202,0x81838183),
    (0x1030103,0x80808080),
    (0x20002,0x1010101),
    (0x810081,0x83000283),
    (0x10081,0x800000),
    (0x10001,0x80),
    (0x202,0x83000081),
    (0x3000001,0x80000080),
    (0x2000000,0x1000001)]
  | 2 => [(0x6020404,0x4060002),
    (0x4060002,0x206),
    (0x4040404,0x206),
    (0x4,0x202),
    (0x4040000,0x20002),
    (0x4000404,0x2020000)]
  | 3 => [(0x80808,0x84000084),
    (0x8c000084,0x848c848c),
    (0x8000000,0x84000084),
    (0x8c840808,0x848c848c),
    (0x40c040c,0x80808080),
    (0x80008,0x4040404),
    (0xc040808,0x80800000),
    (0x8000808,0x4040000),
    (0x4000004,0x80000080)]
  | 4 => [(0x10101010,0x98000088),
    (0x98881010,0x88109800),
    (0x98000088,0x88109800),
    (0x101000,0x88008800),
    (0x10000000,0x88000088),
    (0x10001010,0x88880000)]
  | 5 => [(0x10301030,0x103000),
    (0x10301030,0x20203010),
    (0x20202020,0x103000),
    (0x20202000,0x1010),
    (0x2000,0x101000),
    (0x200020,0x10101010)]
  | 6 => [(0x206000,0x20602060),
    (0x20602060,0x40406020),
    (0x4040,0x40606000),
    (0x200020,0x40606000),
    (0x40400000,0x206000),
    (0x400040,0x20202020),
    (0x4000,0x202000)]
  | 7 => [(0xc0408080,0x80c00040),
    (0x80c00040,0x40c0),
    (0x80808080,0x40c0),
    (0x80,0x4040),
    (0x80800000,0x400040),
    (0x80008080,0x40400000)]
  | _ => []

def extras4 : Word := [0x88000088, 0x88008800, 0x88880000]
def sources4 (j : Nat) := (if j = 4 then extras4 else []) ++ wires raw4

theorem example4 : Single 4 raw4 groups4 sources4 ∧ raw4.length + count groups4 = 87 ∧
    extras4.length = 3 := by
  have a : (raw4.map val).all singleLane := by native_decide
  have b : positions.all (fun j => legal (sources4 j) (groups4 j) &&
      (primary (col j)).all (fun x => ((groups4 j).map val ++ sources4 j).contains x)) := by
    native_decide
  have d : extras4.all (fun x => (x &&& paidMask 4) == 0) := by native_decide
  have l : ∀ j ∈ positions, j ≠ 4 → sources4 j = wires raw4 :=
    fun _ _ n => by simp [sources4,n]
  refine ⟨⟨⟨legalOK (by native_decide),fun x m => singleOK (List.all_eq_true.mp a x m),?_⟩,l⟩,
    by native_decide⟩
  intro j h
  obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp b j h)
  refine ⟨?_,legalOK r,fun {x} m => List.contains_iff_mem.mp (List.all_eq_true.mp s x m)⟩
  by_cases e : j = 4
  · subst j
    rw [if_pos (by decide : dropHigh 4)]
    intro x m
    rw [sources4,if_pos rfl] at m
    rcases List.mem_append.mp m with w|w
    · exact .inr (beq_iff_eq.mp (List.all_eq_true.mp d _ w))
    exact .inl w
  rw [l j h e];split
  · exact fun _ m => .inl m
  rfl

theorem singleOptimum (p : Nat) (s : p = 1 ∨ p = 4) :
    (∃ G Q X, Single p G Q X ∧ G.length + count Q = 87) ∧
    ∀ G Q X, Single p G Q X → 87 ≤ G.length + count Q := by
  refine ⟨?_,fun _ _ _ => lowerSingle s⟩
  rcases s with rfl|rfl
  · exact ⟨raw1,groups1,sources1,example1.1,example1.2.1⟩
  exact ⟨raw4,groups4,sources4,example4.1,example4.2.1⟩
#print axioms MC.Cut.Strip.Back.singleOptimum
end MC.Cut.Strip.Back
