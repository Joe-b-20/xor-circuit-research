import PiecePacking
import Weights

namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

abbrev Flag := BitVec 64
variable {t : Bool} {W A B : Word}

def act (u : Mask) (L : List (Mask × Nat)) :=
  L.foldr (fun a s => (if u.getLsbD a.2 then a.1 else 0) ^^^ s) (0#32)

theorem actPlus (u v : Mask) (L : List (Mask × Nat)) :
    act (u ^^^ v) L = act u L ^^^ act v L := by
  induction L with
  | nil => simp [act]
  | cons a L ih =>
    change (if (u ^^^ v).getLsbD a.2 then a.1 else 0) ^^^ act (u ^^^ v) L =
      ((if u.getLsbD a.2 then a.1 else 0) ^^^ act u L) ^^^
      ((if v.getLsbD a.2 then a.1 else 0) ^^^ act v L)
    rw [BitVec.getLsbD_xor,ih]
    cases u.getLsbD a.2 <;> cases v.getLsbD a.2 <;> simp <;> bv_decide

/-- Coordinates relative to the second basis, computed using the cube of the matrix. -/
def coord (t : Bool) (x : Mask) :=
  let L := (rows t).zipIdx
  act (act (act x L) L) L

theorem coordPlus (t : Bool) (x y : Mask) :
    coord t (x ^^^ y) = coord t x ^^^ coord t y := by
  simp only [coord,actPlus]

def pair (x : Mask) (y : Mask) : Flag := x ++ y
def mark (t : Bool) (x : Mask) :=
  if inputs.contains x then pair x 0 else pair 0 (coord t x)
def weight (x : Flag) := Distance.wt (x.extractLsb' 32 32) + Distance.wt (x.extractLsb' 0 32)
def code (t : Bool) (W : Word) := W.foldr (fun x y => mark t x ^^^ y) (0#64)

theorem flagTest (t : Bool) :
    weight (code t (core t)) = 64 ∧ (core t).length = 64 ∧
      ((core t).all fun x => weight (mark t x) == 1 &&
        (core t).all fun y => x == y || (mark t x &&& mark t y) == 0) = true := by
  cases t <;> native_decide

theorem weightSub (a b : Flag) : weight (a ^^^ b) ≤ weight a + weight b := by
    unfold weight
    rw [BitVec.extractLsb'_xor,BitVec.extractLsb'_xor]
    have h := Distance.sub (a.extractLsb' 32 32) (b.extractLsb' 32 32)
    have v := Distance.sub (a.extractLsb' 0 32) (b.extractLsb' 0 32)
    omega

theorem smaller (t : Bool) (s : W ⊆ core t) : weight (code t W) ≤ W.length := by
  induction W with
  | nil => change weight 0 ≤ 0;decide +kernel
  | cons x W ih =>
    obtain ⟨m,l⟩ := List.cons_subset.mp s
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (flagTest t).2.2 x m)).1
    specialize ih l
    change weight (mark t x ^^^ code t W) ≤ W.length + 1
    have := weightSub (mark t x) (code t W)
    omega

theorem codePerm (t : Bool) (h : A.Perm B) : code t A = code t B := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (mark t x ^^^ ·) ih
  | swap a b L =>
    change mark t b ^^^ (mark t a ^^^ code t L) = mark t a ^^^ (mark t b ^^^ code t L)
    ac_rfl
  | trans _ _ ih k => exact ih.trans k

theorem codeAppend (t : Bool) (A B : Word) :
    code t (A ++ B) = code t A ^^^ code t B := by
  induction A with
  | nil => exact BitVec.zero_xor.symm
  | cons x A ih =>
    change mark t x ^^^ code t (A++B) = (mark t x ^^^ code t A) ^^^ code t B
    rw [ih,BitVec.xor_assoc]

theorem canonical (n : A.Nodup) (s : A ⊆ B) (d : B.Nodup) :
    (B.filter A.contains).Perm A := by
  apply same (d.filter _) n
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_filter]
  exact ⟨And.right,fun m => ⟨s m,m⟩⟩

theorem weightCode (n : W.Nodup) (s : W ⊆ core t) :
    weight (code t W) = W.length := by
  have q := smaller t s
  have nd : (core t).Nodup := by cases t <;> native_decide
  let Z := (core t).filter fun x => !W.contains x
  have z : Z ⊆ core t := fun _ m => (List.mem_filter.mp m).1
  have p : (W ++ Z).Perm (core t) :=
    ((canonical n s nd).symm.append_right _).trans (List.filter_append_perm _ _)
  have k := p.length_eq
  rw [List.length_append,(flagTest t).2.1] at k
  have r := (flagTest t).1
  rw [← codePerm t p,codeAppend] at r
  have b := smaller t z
  have := weightSub (code t W) (code t Z)
  omega

theorem disjointCode (u : A ⊆ core t) (v : B ⊆ core t)
    (a : ∀ x ∈ A, ∀ y ∈ B, x ≠ y) : code t A &&& code t B = 0 := by
  have split (x y z : Flag) (h : x &&& z = 0) (k : y &&& z = 0) :
      (x ^^^ y) &&& z = 0 := by bv_decide
  induction A with
  | nil => exact BitVec.zero_and
  | cons x A ih =>
    obtain ⟨m,f⟩ := List.cons_subset.mp u
    apply split _ _ _ _ (ih f (fun _ l => a _ (List.mem_cons_of_mem _ l)))
    have b := a x List.mem_cons_self
    rw [BitVec.and_comm]
    clear a ih
    induction B with
    | nil => exact BitVec.zero_and
    | cons y B j =>
      obtain ⟨l,i⟩ := List.cons_subset.mp v
      apply split _ _ _ _ (j i (fun _ g => b _ (List.mem_cons_of_mem _ g)))
      have k := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp (flagTest t).2.2 y l)).2 x m
      have r := (b y List.mem_cons_self).symm
      simpa [r] using k

#print axioms MC.Pieces.weightCode
end MC.Pieces
