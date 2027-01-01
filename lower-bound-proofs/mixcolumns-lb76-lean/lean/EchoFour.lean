import EchoCode
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

abbrev Sig := BitVec 4
def count4 (a : Sig) := (a.getLsbD 0).toNat + (a.getLsbD 1).toNat +
  (a.getLsbD 2).toNat + (a.getLsbD 3).toNat
def pack4 (a b c d : Bool) : Sig := BitVec.cons d (BitVec.cons c (BitVec.cons b (BitVec.ofBool a)))
def sig (L : Word) (f : Flag) : Sig :=
  match L with
  | [a,b,c,d] => pack4 (f a) (f b) (f c) (f d)
  | _ => 0

theorem split4 {L : Word} (s : L.length = 4) : ∃ a b c d, L = [a,b,c,d] := by
  obtain _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨x,y⟩⟩⟩⟩⟩ := L <;> simp at s ⊢

theorem sigWt {L : Word} (s : L.length = 4) (f : Flag) : count4 (sig L f) = wt L f := by
  obtain ⟨a,b,c,d,rfl⟩ := split4 s
  simp only [sig,wt,List.filter_cons]
  cases f a <;> cases f b <;> cases f c <;> cases f d <;> rfl

theorem sigAdd {L : Word} (s : L.length = 4) (f h : Flag) :
    sig L (plus f h) = sig L f ^^^ sig L h := by
  obtain ⟨a,b,c,d,rfl⟩ := split4 s
  simp only [sig,pack4,plus,BitVec.cons]
  bv_decide

def pass3 (a b c d : Sig) (n : Nat) : Bool :=
  decide (1 ≤ count4 (a ^^^ d) + n ∧ 1 ≤ count4 (b ^^^ d) + n ∧
    1 ≤ count4 (c ^^^ d) + n ∧ 2 ≤ count4 (a ^^^ b ^^^ d) + n ∧
    2 ≤ count4 (a ^^^ c ^^^ d) + n ∧ 2 ≤ count4 (b ^^^ c ^^^ d) + n ∧
    3 ≤ count4 (a ^^^ b ^^^ c ^^^ d) + n)

def star (a b c : Sig) : Bool :=
  decide (count4 a = 2 ∧ count4 b = 2 ∧ count4 c = 2 ∧
    count4 (a &&& b &&& c) = 1 ∧ a ^^^ b ^^^ c = 15)

def fair (a b c : Sig) : Bool := pass3 a b c 0 0
def lone (a b c : Sig) : Bool := decide (count4 a = 1 ∨ count4 b = 1 ∨ count4 c = 1)

def rule (a b c d : Sig) : Bool :=
  !fair a b c || lone a b c || (star a b c &&
    (!pass3 a b c d 1 || decide (count4 d ≤ 1 ∨ d = a ∨ d = b ∨ d = c)) &&
    (!pass3 a b c d 0 || decide (d = 0 ∨ d = a &&& b &&& c)))

def alphabet : List Sig := (List.range 16).map (BitVec.ofNat 4)

theorem letter (a : Sig) : a ∈ alphabet :=
  List.mem_map.mpr ⟨a.toNat,List.mem_range.mpr a.isLt,by simp⟩

theorem table (a b c d : Sig) : rule a b c d := by
  have k : alphabet.all (fun a => alphabet.all (fun b =>
      alphabet.all (fun c => alphabet.all (rule a b c)))) := by native_decide
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp k a (letter _)) b (letter _)) c (letter _)) d (letter _)

theorem shape {a b c : Sig} (y : fair a b c) (n : ¬lone a b c) :
    star a b c ∧ (∀ d, pass3 a b c d 1 → count4 d ≤ 1 ∨ d = a ∨ d = b ∨ d = c) ∧
    ∀ d, pass3 a b c d 0 → d = 0 ∨ d = a &&& b &&& c := by
  have v (d) := table a b c d
  simp only [rule,y,Bool.not_true,Bool.false_or,Bool.eq_false_iff.mpr n,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at v
  refine ⟨(v 0).1.1,fun d h => (v d).1.2.resolve_left ?_,fun d h => (v d).2.resolve_left ?_⟩
  all_goals simp [h]

theorem fullCount (a : Sig) : 4 ≤ count4 a → a = 15 := by
  have t : ∀ a : BitVec 4, 4 ≤ count4 a → a = 15 := by native_decide
  exact t a

theorem complementCount (a : Sig) : count4 a + count4 (15 ^^^ a) = 4 := by
  have t : ∀ a : BitVec 4, count4 a + count4 (15 ^^^ a) = 4 := by native_decide
  exact t a

end
end MC.Cut.Strip.Echo
