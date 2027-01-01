import PieceBudget
import DualMass
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4900000
set_option maxRecDepth 8000
variable {t : Bool} {F T : Program} {W U : Word} {p : Piece}

theorem pulseCount {g : Gate} {f : Test} (v : Pulse F g f)
    {J : Program} (n : J.Nodup) (s : J ⊆ F) :
    parity f (J.flatMap eqn) = J.contains g := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    obtain ⟨i,d⟩ := List.nodup_cons.mp n
    obtain ⟨m,u⟩ := List.cons_subset.mp s
    rw [List.flatMap_cons,parity_append,v.2 j m,ih d u]
    by_cases h : j = g
    · subst j;simp [i]
    simp [beq_eq_false_iff_ne.mpr h,Ne.symm h]

theorem readsPiece {tag : Gate → Mask} (v : Reads t F tag) (a : Good p)
    (i : p.word ⊆ core t) (n : p.gates.Nodup) (s : p.gates ⊆ F) :
    ∀ g ∈ F, signal t p.word (tag g) = p.gates.contains g := by
  intro g m
  obtain ⟨f,j,r⟩ := v g m
  have sub (Y : Word) (u : Y ⊆ core t) : parity (read t (tag g)) Y = parity f Y := by
    induction Y with
    | nil => rfl
    | cons y Y ih =>
      obtain ⟨l,u⟩ := List.cons_subset.mp u
      change (read t (tag g) y ^^ parity _ Y) = (f y ^^ parity f Y)
      rw [r y l,ih u]
  rw [signal,sub _ i,a.parityEq,pulseCount j n s]

theorem genuine (q : Duality t F T U) (a : Good p) (i : p.word ⊆ core t)
    (n : p.gates.Nodup) (s : p.gates ⊆ F) :
    mass (!t) T (signal t p.word) = p.gates.length ∧ 0 < p.word.length := by
  obtain ⟨tag,d,v⟩ := realize q.ok q.fr q.recd
  have e := readsPiece v a i n s
  refine ⟨(q.bill _).trans (exactFilter q.fr n s d e),?_⟩
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos a.used
  apply Nat.pos_of_ne_zero
  intro h
  have x := (e _ (s m)).trans (List.contains_iff_mem.mpr m)
  rw [List.eq_nil_of_length_eq_zero h] at x
  exact Bool.false_ne_true x

/-- The tests are compatible with exactly the same reading of every gate. -/
theorem simultaneously {B : Blocks} {L : Program} (q : Duality t F T U)
    (r : Partition L W B) (s : W ⊆ core t) (j : L.Sublist F) :
    ∃ tag, U = F.map tag ∧ Reads t F tag ∧
      ∀ p ∈ B, 0 < p.word.length ∧
        mass (!t) T (signal t p.word) = p.gates.length ∧
        ∀ g ∈ F, signal t p.word (tag g) = p.gates.contains g := by
  obtain ⟨tag,d,v⟩ := realize q.ok q.fr q.recd
  refine ⟨tag,d,v,?_⟩
  intro p m
  have h := r.inside m
  have a := r.valid.1 _ m
  have k : p.word ⊆ core t := fun _ c => s (h.1 c)
  have l : p.gates ⊆ F := fun _ c => j.subset (h.2 c)
  have n := (includedGates m).nodup (r.onGates.nodup_iff.mpr (j.nodup (gatesND q.fr)))
  have y := genuine q a k n l
  exact ⟨y.2,y.1,readsPiece v a k n l⟩

#print axioms MC.Pieces.simultaneously
end MC.Pieces
