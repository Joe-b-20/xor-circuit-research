import PieceLeaves
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4100000
set_option maxRecDepth 6500

abbrev Tests := List Test
def markedAt (S : Tests) (x : Mask) := (S.filter fun f => f x).length
def cost (G : Program) (D : Test) := (G.filter fun g => D g.1 && D g.2).length
def sound (D : Test) := Additive D ∧ ∃ x, D x = true
def touches (g : Gate) (f : Test) := f g.1 || f g.2
def unionTest (S : Tests) (x : Mask) := decide (markedAt S x % 2 = 1)

variable {S : Tests} {D : Test} {G : Program}

structure Colors (G : Program) (D : Test) (S : Tests) : Prop where
  soundness : ∀ f ∈ S, sound f
  cover : ∀ x ∈ wires G, markedAt S x = (D x).toNat
  charge : (inputs.filter D).length ≤ cost G D + S.length

theorem unionPlus (v : ∀ f ∈ S, Additive f) : Additive (unionTest S) := by
  intro x y
  induction S with
  | nil => rfl
  | cons f S ih =>
    specialize ih (fun _ i => v _ (List.mem_cons_of_mem _ i))
    have eq (z : Mask) : unionTest (f::S) z = (f z ^^ unionTest S z) := by
      unfold unionTest markedAt
      rw [List.filter_cons]
      cases e : f z <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
    rw [eq,eq,eq,ih,v _ List.mem_cons_self];bv_decide

theorem addMark (S : Tests) (f : Test) (x : Mask) :
    markedAt (f::S) x = (f x).toNat + markedAt S x := by
  unfold markedAt
  rw [List.filter_cons]
  by_cases i : f x = true <;> simp [i,Nat.add_comm]

theorem unionSize (S : Tests) (g : Gate) :
    (S.filter (touches g)).length ≤ markedAt S g.1 + markedAt S g.2 := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons f S ih =>
    rw [List.filter_cons,addMark,addMark]
    cases h : f g.1 <;> cases j : f g.2 <;> simp [touches,h,j] at ih ⊢ <;> omega

theorem onValue {g : Gate} (a : Additive D) (k : ∀ f ∈ S, Additive f)
    (h : markedAt S g.1 = (D g.1).toNat) (i : markedAt S g.2 = (D g.2).toNat)
    (o : (D g.1 && D g.2) = false) : markedAt S (val g) = (D (val g)).toNat := by
  have aux (V : Tests) (c : ∀ f ∈ V, Additive f)
      (u : markedAt V g.1 = 0 ∨ markedAt V g.2 = 0) :
      markedAt V (val g) = markedAt V g.1 + markedAt V g.2 := by
    induction V with
    | nil => rfl
    | cons f V ih =>
      specialize ih (fun _ m => c _ (List.mem_cons_of_mem _ m))
      have e : f (val g) = (f g.1 ^^ f g.2) := c _ List.mem_cons_self _ _
      simp only [addMark,e] at u ⊢
      have m := ih (by omega)
      cases r : f g.1 <;> cases b : f g.2 <;>
        simp only [r,b,Bool.toNat_true,Bool.toNat_false,Bool.false_xor,Bool.true_xor,
          Bool.not_true,Bool.not_false] at u ⊢ <;> omega
  have u : markedAt S g.1 = 0 ∨ markedAt S g.2 = 0 := by
    rw [h,i];cases p : D g.1 <;> cases q : D g.2 <;> simp_all
  rw [aux S k u,h,i,val,a]
  cases p : D g.1 <;> cases q : D g.2 <;> simp_all

theorem cutTests (S : Tests) (g : Gate) (x : Mask) :
    markedAt S x = markedAt (S.filter (touches g)) x +
    markedAt (S.filter fun f => !touches g f) x := by
  have e := ((List.filter_append_perm (touches g) S).filter (fun f => f x)).length_eq
  rw [List.filter_append,List.length_append] at e;exact e.symm

theorem touched (S : Tests) (g : Gate) :
    markedAt (S.filter fun f => !touches g f) g.1 = 0 ∧
    markedAt (S.filter fun f => !touches g f) g.2 = 0 := by
  induction S with
  | nil => exact ⟨rfl,rfl⟩
  | cons f S ih =>
    unfold markedAt at *
    cases p : f g.1 <;> cases q : f g.2 <;> simp [touches,p,q] at ih ⊢ <;> exact ih

#print axioms MC.Pieces.onValue
end MC.Pieces
