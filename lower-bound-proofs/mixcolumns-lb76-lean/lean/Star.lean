import FiveSlots

/-! The weight-ten quotient and the six-form bound are explicit
hypotheses. This file derives the five-slot contradiction from them. -/
namespace MC.Slots
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

abbrev Tag := BitVec 3
def tag (g : Nat → Tag) (ys : Masks) : Tag := (ys.map g).foldr (· ^^^ ·) 0
def support (ys : Masks) : Nat := ys.foldl (· ^^^ ·) 0
def packet (xs ys : Masks) : Prop := ys.Nodup ∧ ys ⊆ xs ∧ ys ≠ []
def arm (xs ys : Masks) (i : Nat) : Prop :=
  packet xs ys ∧ support ys = (1 <<< i) ∧ (ys.map cost).sum ≤ 6
def cycle (xs ys : Masks) : Prop := packet xs ys ∧ support ys = 0

instance (xs ys : Masks) : Decidable (packet xs ys) := by unfold packet; infer_instance
instance (xs ys : Masks) (i : Nat) : Decidable (arm xs ys i) := by unfold arm; infer_instance
instance (xs ys : Masks) : Decidable (cycle xs ys) := by unfold cycle; infer_instance

def Independent (g : Nat → Tag) (xs : Masks) : Prop :=
  ∀ ys, cycle xs ys → tag g ys ≠ 0

def Distance (g : Nat → Tag) (xs : Masks) : Prop :=
  ∀ ys, cycle xs ys → (ys.map cost).sum < 12 → tag g ys = 0

/-- Four short forms with the same evaluated auxiliary value live
in an affine subspace of dimension at most two in the three-bit quotient.
If all four are different, their XOR must vanish. -/
def Flat (g : Nat → Tag) (xs : Masks) : Prop :=
  ∀ i ∈ positions, ∀ a b c d,
    arm xs a i → arm xs b i → arm xs c i → arm xs d i →
    tag g a = tag g b ∨ tag g a = tag g c ∨ tag g a = tag g d ∨
    tag g b = tag g c ∨ tag g b = tag g d ∨ tag g c = tag g d ∨
    tag g a ^^^ tag g b ^^^ tag g c ^^^ tag g d = 0

private theorem combine (g : Nat → Tag) (a b : Masks) :
    tag g (a ++ b) = tag g a ^^^ tag g b := by
  induction a with
  | nil => simp [tag]
  | cons x xs ih =>
    change g x ^^^ tag g (xs ++ b) = (g x ^^^ tag g xs) ^^^ tag g b
    rw [ih,BitVec.xor_assoc]

private theorem arms {i : Nat} (hi : i ∈ positions) :
    ∃ a b c d : Masks,
      arm (star i) a i ∧ arm (star i) b i ∧ arm (star i) c i ∧ arm (star i) d i ∧
      cycle (star i) (a ++ b) ∧ cycle (star i) (a ++ c) ∧ cycle (star i) (a ++ d) ∧
      cycle (star i) (b ++ c) ∧ cycle (star i) (b ++ d) ∧ cycle (star i) (c ++ d) ∧
      cycle (star i) (a ++ b ++ c ++ d) := by
  have small : i < 5 := List.mem_range.mp hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨[2,3],[4,5],[8,9],[16,17],by decide⟩
  · exact ⟨[1,3],[4,6],[8,10],[16,18],by decide⟩
  · exact ⟨[1,5],[2,6],[8,12],[16,20],by decide⟩
  · exact ⟨[1,9],[2,10],[4,12],[16,24],by decide⟩
  · exact ⟨[1,17],[2,18],[4,20],[8,24],by decide⟩

theorem transpose_count {xs : Masks} {g : Nat → Tag}
    (sub : xs.Sublist (domain 1)) (ind : Independent g xs)
    (dist : Distance g xs) (flat : Flat g xs) : xs.length ≤ 7 := by
  have nd : xs.Nodup := List.Nodup.sublist sub (by decide)
  have large : Long xs := by
    intro ys sy ne z
    have c : cycle xs ys := ⟨⟨nd.sublist sy,sy.subset,ne⟩,z⟩
    exact Nat.le_of_not_lt (fun short => ind ys c (dist ys c short))
  apply Nat.le_of_not_lt
  intro gt
  obtain ⟨i,hi,rfl⟩ := forced_star sub large gt
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd,abcd⟩ := arms hi
  have different (p q : Masks) (h : cycle (star i) (p ++ q)) : tag g p ≠ tag g q := by
    intro eq
    apply ind _ h
    rw [combine,eq,BitVec.xor_self]
    rfl
  rcases flat i hi a b c d ha hb hc hd with w|w|w|w|w|w|w
  · exact different _ _ ab w
  · exact different _ _ ac w
  · exact different _ _ ad w
  · exact different _ _ bc w
  · exact different _ _ bd w
  · exact different _ _ cd w
  · apply ind _ abcd
    rw [combine,combine,combine,w]

#print axioms MC.Slots.transpose_count
end MC.Slots
