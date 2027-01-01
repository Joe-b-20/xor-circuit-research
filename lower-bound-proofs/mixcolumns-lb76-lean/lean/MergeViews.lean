import CompleteCuts
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Parallel
open MC.Innovations (sums)
open Spill
variable {M N : Mask} {I : Word}

/-- A gate can be charged twice only if both sides use it. The two
    versions may agree on the result but disagree on the operands. -/
def double (F : List Gate) (B : Nat → Bool) (M N : Mask) (g : Gate) :=
  active F B M g && active F (complement B) N g

def gone (F : List Gate) (B : Nat → Bool) (M N : Mask) (g : Gate) :=
  raw F g && !active F B M g && !active F (complement B) N g

def differing (F : List Gate) (B : Nat → Bool) (M N : Mask)
    (φ : Gate → Gate → Bool) (g : Gate) :=
  double F B M N g && φ (shift M g) (shift N g)

def byValue (g h : Gate) := val g != val h
def byPair (g h : Gate) := g != h

def leftRun (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (F.filter (active F B M)).map (shift M)

def chargeRight (F : List Gate) (B : Nat → Bool) (M N : Mask)
    (φ : Gate → Gate → Bool) (g : Gate) :=
  active F (complement B) N g && (!active F B M g || φ (shift M g) (shift N g))

def merged (F : List Gate) (B : Nat → Bool) (M N : Mask) (φ : Gate → Gate → Bool) :=
  (F.filter (chargeRight F B M N φ)).map (shift N) ++ leftRun F B M

def D (F : List Gate) (B : Nat → Bool) (M N : Mask) :=
  (F.filter (gone F B M N)).length
def V (F : List Gate) (B : Nat → Bool) (M N : Mask) :=
  (F.filter (differing F B M N byValue)).length
def changed (F : List Gate) (B : Nat → Bool) (M N : Mask) :=
  (F.filter (differing F B M N byPair)).length

theorem rawCount (F : List Gate) : (F.filter (raw F)).length = alone F whole := by
  have rawEq : F.filter (raw F) = remnant F whole := by
    apply List.filter_congr
    intro g m
    simp [Spill.raw,wanted,whole,reaches]
  rw [rawEq];unfold alone
  have := splitLength F whole; omega

theorem account (F : List Gate) (B : Nat → Bool) (M N : Mask) (φ : Gate → Gate → Bool) :
    (merged F B M N φ).length + D F B M N =
      alone F whole + (F.filter (differing F B M N φ)).length := by
  rw [merged,leftRun,D,List.length_append,List.length_map,List.length_map,←rawCount]
  suffices ∀ L : List Gate, (L.filter (chargeRight F B M N φ)).length +
      (L.filter (active F B M)).length + (L.filter (gone F B M N)).length =
      (L.filter (raw F)).length + (L.filter (differing F B M N φ)).length from this F
  intro L
  induction L with
  | nil => simp
  | cons g L ih =>
    have u {B M} (t : active F B M g) : raw F g :=
      decide_eq_true (of_decide_eq_true (Bool.and_eq_true_iff.mp t).1).1
    have k := @u B M
    have z := @u (complement B) N
    simp only [List.filter_cons,apply_ite List.length,List.length_cons,chargeRight,
      gone,differing,double]
    grind

theorem runLeft (p : Valid F) (w : Window B M) :
    containsAll (0 :: stage F) (leftRun F B M) := by
  have z : ∀ x ∈ 0 :: stage F, x &&& M ∈ 0 :: stage F := by
    intro x m
    rcases stageProject p w m with e|e <;> rw [e]
    · exact List.mem_cons_self
    exact m
  have d := (viewRun (sideRun p B) (fun x => x &&& M) (by intro x y;bv_decide) z).1
  change containsAll (0::stage F) ((((F.filter (onSide F B)).filter (live F M))).map (shift M)) at d
  rw [List.filter_filter] at d
  have eq : (fun g => live F M g && onSide F B g) = active F B M := by
    funext g; simp [active,Bool.and_comm]
  rw [eq] at d
  exact d

variable {φ : Gate → Gate → Bool}
def safe (φ : Gate → Gate → Bool) := ∀ g h, ¬φ g h → val g = val h

theorem safeValue : safe byValue := by simp [safe,byValue]
theorem safePair : safe byPair := by simp [safe,byPair]

theorem mergeRun (p : Valid F) (w : Window B M) (z : Window (complement B) N) (s : safe φ) :
    containsAll (free F whole) (merged F B M N φ) ∧
    (leftRun F (complement B) N).map val ++ free F whole ⊆
      (merged F B M N φ).map val ++ free F whole := by
  have left := Bundle.monoRun (runLeft p w) (outsideOK p whole).2.1
  let I := (leftRun F B M).map val ++ free F whole
  have sub : free F whole ⊆ I := fun _ i => List.mem_append.mpr (.inr i)
  have right := Bundle.monoRun (runLeft p z) ((outsideOK p whole).2.1.trans sub)
  let C := fun g => !active F B M g || φ (shift M g) (shift N g)
  have sa (g) (_ : g ∈ F.filter (active F (complement B) N)) (n : ¬C g) :
      val (shift N g) ∈ I := by
    have r : active F B M g := by apply Classical.byContradiction;intro e;exact n (by simp [C,e])
    have f := s (shift M g) (shift N g) (fun e => n (Bool.or_eq_true_iff.mpr (.inr e)))
    rename_i h
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨shift M g,List.mem_map_of_mem
      (List.mem_filter.mpr ⟨(List.mem_filter.mp h).1,r⟩),f⟩))
  have y := reuseList (shift N) C right sa
  have eq : (F.filter (active F (complement B) N)).filter C = F.filter (chargeRight F B M N φ) := by
    rw [List.filter_filter];apply List.filter_congr;intro g _;exact Bool.and_comm _ _
  rw [eq] at y
  refine ⟨ready left y.1,?_⟩
  rw [merged,List.map_append,List.append_assoc]
  intro x m;exact y.2 (List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun t => sub t)))
end Parallel
end
end MC.Cut.Strip.Fold.Triad.Core
