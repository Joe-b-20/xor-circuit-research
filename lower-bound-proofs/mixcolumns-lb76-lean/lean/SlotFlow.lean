import MarkRank
namespace MC.Mark
attribute [local irreducible] MC.Innovations.lab MC.Short.oddMask
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

theorem flip (x y z : Mask) (e : x ^^^ y = z) : x ^^^ z = y := by
  rw [← e,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

theorem rule {t : Bool} {S : Word} {f : Test} (ad : Additive f)
    (one : ∀ x ∈ pairs (core t), ∀ y ∈ pairs (core t), x ^^^ y ∈ S →
      f (lab t x ^^^ lab t y) = false)
    (two : ∀ x ∈ S, ∀ y ∈ S, f (lab t (x ^^^ y)) = false)
    {x y z : Mask} {i j k : Bool}
    (a : Scalar t f S x i) (b : Scalar t f S y j) (c : Scalar t f S z k)
    (eq : x ^^^ y = z) : (i ^^ j) = k := by
  have h1 {u v : Mask} (hu : u ∈ pairs (core t)) (hv : v ∈ pairs (core t)) (m : u ^^^ v ∈ S) :
      f (lab t u) = f (lab t v) := by
    have p := one u hu v hv m
    rw [ad _ _] at p
    exact (Bool.xor_right_inj.mp (p.trans (Bool.xor_self _).symm)).symm
  have e := flip _ _ _ eq
  have q := flip _ _ _ ((BitVec.xor_comm y x).trans eq)
  rcases a with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases b with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
    rcases c with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [← ad _ _,pair_law u v w eq]
  · exact (ad _ _).symm.trans (one _ u _ v (eq.symm ▸ w))
  · rw [Bool.xor_false];exact h1 u w (e.symm ▸ v)
  · rw [Bool.xor_false];exact q ▸ two _ v _ w
  · rw [Bool.false_xor];exact h1 v w (q.symm ▸ u)
  · rw [Bool.false_xor];exact e ▸ two _ u _ w
  · rw [Bool.false_xor];exact (eq ▸ two _ u _ v).symm
  · rfl

theorem slotRank {t : Bool} {S : Word} (sys : ShortSystem t S) (D : Word)
    (one : ∀ x ∈ pairs (core t), ∀ y ∈ pairs (core t), x ^^^ y ∈ S →
      lab t x ^^^ lab t y ∈ D)
    (two : ∀ x ∈ S, ∀ y ∈ S, lab t (x ^^^ y) ∈ D ∨ lab t (x ^^^ y) = 0) :
    width t ≤ D.length := by
  apply dotRank
  intro f ad z v m
  have a : Agrees (core t) S (read t f) := by
    intro _ _ _ _ _ _ i j k eq
    apply rule ad _ _ (scalar sys.1 ad i) (scalar sys.1 ad j) (scalar sys.1 ad k) eq
    · exact fun _ h _ l d => z _ (one _ h _ l d)
    intro x hx y hy
    rcases two x hx y hy with h|e
    · exact z _ h
    · rw [e,addZero ad]
  have zi : Zero (read t f) inputs := by
    intro x hx
    rw [read,(facts t).1 _ hx,addZero ad];simp
  have l := (facts t).2.1 _ m
  have p := sys.2 _ a zi v (List.mem_append.mpr (.inl l.1))
  rwa [read,if_pos l.2] at p

end MC.Mark
