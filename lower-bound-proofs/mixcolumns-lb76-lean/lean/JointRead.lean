import JointOps
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes TwoHoles
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {T W : List (Nib × Mask)} {g : Gate}

def aligned (T W : List (Nib × Mask)) :=
  ∀ i ∈ TwoHoles.axes8, TwoHoles.reads (TwoHoles.atBit T i) ^^^
    TwoHoles.reads (TwoHoles.atBit W i) = TwoHoles.columnSig i

def joinQ (g : Gate) (T W : List (Nib × Mask)) :=
  if allExt g then (hit (val g) W,edge g)::T else T

def startQ : List (Nib × Mask) := [(1,row 2),(2,row 10),(4,row 18),(8,row 26)]

theorem startAlign : aligned startQ [] := by
  have t : axes8.all fun i => (TwoHoles.reads (atBit startQ i) ^^^
    TwoHoles.reads (atBit [] i)) == columnSig i := by native_decide
  exact fun i mi => beq_iff_eq.mp (List.all_eq_true.mp t _ mi)

private theorem bitObserve (T : List (Nib × Mask)) (i : Nat) :
    TwoHoles.reads (atBit T i) = observe (fun x => x.getLsbD i) T := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    obtain ⟨s,x⟩ := a
    rw [readHead,observe,ih]

private theorem bitRest (x : Mask) (T : List (Nib × Mask)) (i : Nat) :
    TwoHoles.reads (atBit T i) =
    (if x.getLsbD i then hit x T else 0) ^^^ TwoHoles.reads (atBit (rest x T) i) := by
  rw [bitObserve,bitObserve]
  exact splitRead _ x T

theorem pullAlign (g : Gate) (q : aligned T W) : aligned (pull g T) W := by
  intro i mi
  have h := q i mi
  rw [bitRest (val g) T i] at h
  rw [pull,readHead,readHead]
  simp only [val,BitVec.getLsbD_xor] at h ⊢
  bv_decide

theorem liftAlign (g : Gate) (q : aligned T W) : aligned (rest (val g) T) (liftW g T W) := by
  intro i mi
  have h := q i mi
  rw [bitRest (val g) T i] at h
  rw [liftW,readHead,readHead]
  simp only [val,BitVec.getLsbD_xor] at h ⊢
  bv_decide

private theorem bitMoved (x y : Mask) (W : List (Nib × Mask)) (i : Nat) :
    TwoHoles.reads (atBit (moved x y W) i) =
    (if y.getLsbD i then hit x W else 0) ^^^ TwoHoles.reads (atBit (rest x W) i) := by
  rw [moved]
  split
  next h => simp [h]
  exact readHead _ _ _

private theorem bitJoinQ (j : Seventh.incoming g) (T W : List (Nib × Mask)) (i : Nat) (mi : i ∈ axes8) :
    TwoHoles.reads (atBit (joinQ g T W) i) =
    (if (edge g).getLsbD i then hit (val g) W else 0) ^^^ TwoHoles.reads (atBit T i) := by
  rw [joinQ]
  split
  · exact readHead _ _ _
  next h =>
    have z : Triple.ext (edge g) = 0 := by
      apply Classical.byContradiction
      intro n
      exact h (Bool.and_eq_true_iff.mpr ⟨j,bne_iff_ne.mpr n⟩)
    have t := List.all_eq_true.mp (show axes8.all fun i =>
      (stripe 1 ||| stripe 2 ||| stripe 4).getLsbD i by native_decide) i mi
    have v := congrArg (fun a : Mask => a.getLsbD i) z
    simp [Triple.ext,t] at v
    simp [v]

theorem enterAlign (j : Seventh.incoming g) (q : aligned T W) :
    aligned (joinQ g T W) (moved (val g) (tail g) W) := by
  intro i mi
  have h := q i mi
  have e : val g = edge g ^^^ tail g := by
    unfold edge tail val
    split <;> bv_decide
  rw [bitRest (val g) W i] at h
  rw [bitJoinQ j T W i mi,bitMoved]
  rw [e,BitVec.getLsbD_xor] at h
  rw [e]
  bv_decide

#print axioms startAlign
#print axioms pullAlign
#print axioms liftAlign
#print axioms enterAlign
end MC.Cut.Strip.Fold.Triad.Exterior
