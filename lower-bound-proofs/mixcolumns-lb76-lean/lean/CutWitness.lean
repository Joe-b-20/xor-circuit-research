import CutNinety
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800

def first90 : List Gate := [(0x8000,0x80000000),
  (0x8000,0x800000),
  (0x80,0x80000000),
  (0x80,0x800000),
  (0x4000,0x400000),
  (0x40,0x40000000),
  (0x40,0x400000),
  (0x200000,0x20000000),
  (0x20,0x200000),
  (0x20,0x2000),
  (0x100000,0x10000000),
  (0x1000,0x10000000),
  (0x10,0x1000),
  (0x800,0x8000000),
  (0x800,0x80000),
  (0x8,0x8000000),
  (0x400,0x4000000),
  (0x4,0x4000000),
  (0x4,0x40000),
  (0x2000000,0x20202),
  (0x200,0x20002),
  (0x2,0x2000000),
  (0x2,0x20000),
  (0x100,0x1000000),
  (0x100,0x10000),
  (0x1,0x1000000)]
def rest90 : Nat → List Gate
  | 0 => [(0x10100,0x80000081),
    (0x80000081,0x1800180),
    (0x1000001,0x818000),
    (0x1800180,0x818000),
    (0x10000,0x808000),
    (0x1000100,0x800080),
    (0x1,0x80000080)]
  | 1 => [(0x818300,0x83008102),
    (0x2020202,0x818300),
    (0x81020283,0x83008102),
    (0x3000102,0x80008000),
    (0x2000002,0x1000100),
    (0x1020203,0x80000080),
    (0x20202,0x1000001),
    (0x10300,0x808000),
    (0x200,0x10100)]
  | 2 => [(0x2000402,0x4020006),
    (0x4000400,0x60604),
    (0x4020006,0x60604),
    (0x2020202,0x2040406),
    (0x4000004,0x20002),
    (0x40004,0x2000402),
    (0x400,0x2000002)]
  | 3 => [(0x8400008c,0x8840884),
    (0x8840884,0x88c8c),
    (0x8000008,0x88c8c),
    (0x84008400,0x8408088c),
    (0x4000400,0x80008000),
    (0x8040804,0x800080),
    (0x8000800,0x40004),
    (0x80800,0x8400008c),
    (0x400000c,0x80000080),
    (0x8,0x4000004)]
  | 4 => [(0x1010,0x88100088),
    (0x888810,0x98009800),
    (0x10100000,0x888810),
    (0x88100088,0x98009800),
    (0x18001800,0x80008000),
    (0x10001000,0x8000800),
    (0x8100008,0x80000080),
    (0x100000,0x8000008),
    (0x80810,0x808000),
    (0x10,0x80800)]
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
  | 7 => [(0x808000,0x400000c0),
    (0x400000c0,0x80408040),
    (0x80000080,0xc04000),
    (0x80408040,0xc04000),
    (0x800000,0x404000),
    (0x80008000,0x400040),
    (0x80,0x40000040)]
  | _ => []

def legal (I : Word) : List Gate → Bool
  | [] => true
  | g::G => (G.map val ++ I).contains g.1 && (G.map val ++ I).contains g.2 && legal I G
theorem legalOK {I : Word} {G : List Gate} (q : legal I G) : containsAll I G := by
  induction G with
  | nil => exact True.intro
  | cons g G ih =>
    obtain ⟨v,b⟩ := Bool.and_eq_true_iff.mp q
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp v
    exact ⟨List.contains_iff_mem.mp a,List.contains_iff_mem.mp c,ih b⟩

def Separated (G : List Gate) (Q : Nat → List Gate) : Prop :=
  containsAll inputs G ∧ (∀ x ∈ G.map val, Pure x) ∧ Supplies (wires G) Q

theorem built90 : Separated first90 rest90 ∧ first90.length + count rest90 = 90 := by
  have a : (first90.map val).all singleLane := by native_decide
  have b : positions.all (fun j => legal (wires first90) (rest90 j) &&
      (primary (col j)).all (fun x => ((rest90 j).map val ++ wires first90).contains x)) := by
    native_decide
  refine ⟨⟨legalOK (by native_decide),fun x m => singleOK (List.all_eq_true.mp a x m),?_⟩,
    by native_decide⟩
  intro j h
  obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp b j h)
  exact ⟨legalOK r,fun {x} m => List.contains_iff_mem.mp (List.all_eq_true.mp s x m)⟩

theorem optimalSeparated :
    (∃ G Q, Separated G Q ∧ G.length + count Q = 90) ∧
    ∀ G Q, Separated G Q → 90 ≤ G.length + count Q :=
  ⟨⟨first90,rest90,built90⟩,fun _ _ h => pure90 h.1 h.2.1 h.2.2⟩

theorem control :
    Computes witness ∧ witness.length = 88 ∧ Reads false witness Example.tag ∧
    (stage witness).length = 58 ∧
    (positions.map (portion (stage witness) Example.tag witness)) = [8,12,7,11,11,7,6,7] ∧
    spill (stage witness) witness Example.tag = 7 ∧
    discount (stage witness) witness Example.tag = 0 :=
  ⟨correct88,size88,Example.verified,by native_decide⟩
#print axioms MC.Cut.optimalSeparated
#print axioms MC.Cut.control
end MC.Cut
