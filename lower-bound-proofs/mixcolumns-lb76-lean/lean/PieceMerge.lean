import Count

namespace MC.Pieces
open MC.Sharing
set_option maxHeartbeats 3000000

abbrev Program := List Gate
abbrev BitTest := Mask → Bool
def fires (L : Program) (x : Mask) := parity (fun y => x == y) (L.flatMap eqn)
def Shows (L : Program) (W : Word) : Prop := ∀ x, fires L x = W.contains x

theorem sumAppend (A B : Word) : xx (A ++ B) = xx A ^^^ xx B := by
  induction A with
  | nil => simp [xx]
  | cons x A ih =>
    change x ^^^ xx (A ++ B) = (x ^^^ xx A) ^^^ xx B
    rw [ih,BitVec.xor_assoc]

theorem sumErase {A : Word} {x : Mask} (m : x ∈ A) : xx A = x ^^^ xx (A.erase x) :=
  xx_perm (List.perm_cons_erase m)

theorem testErase {A : Word} {x : Mask} (f : BitTest) (m : x ∈ A) :
    parity f A = (f x ^^ parity f (A.erase x)) := parity_perm (List.perm_cons_erase m) f

/-- Remove pairs of equal signals, preserving their XOR and every incidence parity. -/
theorem simplify (A : Word) :
    ∃ S : Word, S.Nodup ∧ S ⊆ A ∧ S.length ≤ A.length ∧ xx S = xx A ∧
      ∀ f, parity f S = parity f A := by
  induction A with
  | nil => exact ⟨[],by simp,List.Subset.refl _,Nat.le_refl 0,rfl,fun _ => rfl⟩
  | cons a A ih =>
    obtain ⟨S,d,s,l,v,p⟩ := ih
    by_cases i : a ∈ S
    · refine ⟨S.erase a,d.erase _,fun _ m => List.mem_cons_of_mem _ (s (List.mem_of_mem_erase m)),
        ?_,?_,?_⟩
      · rw [List.length_erase_of_mem i,List.length_cons];omega
      · change _ = a ^^^ xx A
        rw [← v,sumErase i,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
      intro f
      change _ = (f a ^^ parity f A)
      rw [← p f,testErase f i,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    refine ⟨a::S,List.nodup_cons.mpr ⟨i,d⟩,List.cons_subset_cons _ s,by simpa,?_,?_⟩
    · change a ^^^ xx S = a ^^^ xx A
      rw [v]
    intro f
    change (f a ^^ parity f S) = (f a ^^ parity f A)
    rw [p]

structure Piece where
  gates : Program
  word : Word
  deriving DecidableEq

structure Good (p : Piece) : Prop where
  used : 0 < p.gates.length
  nd : p.word.Nodup
  zero : xx p.word = 0
  cost : p.word.length ≤ p.gates.length + 2
  parityEq : ∀ f, parity f p.word = parity f (p.gates.flatMap eqn)

theorem single (g : Gate) : ∃ p, Good p ∧ p.gates = [g] := by
  obtain ⟨S,d,_,l,v,t⟩ := simplify (eqn g)
  have z : xx (eqn g) = 0 := by
    change g.1 ^^^ (g.2 ^^^ ((g.1 ^^^ g.2) ^^^ 0#32)) = 0
    bv_decide
  refine ⟨⟨[g],S⟩,⟨Nat.zero_lt_succ _,d,v.trans z,l,?_⟩,rfl⟩
  intro f
  simpa using t f

/-- Joining at a common signal removes at least two occurrences. -/
theorem join {p q : Piece} {x : Mask} (a : Good p) (b : Good q)
    (u : x ∈ p.word) (w : x ∈ q.word) :
    ∃ r, Good r ∧ r.gates = p.gates ++ q.gates := by
  obtain ⟨S,d,_,l,v,t⟩ := simplify (p.word.erase x ++ q.word.erase x)
  refine ⟨⟨p.gates ++ q.gates,S⟩,⟨?_,d,?_,?_,?_⟩,rfl⟩
  · change 0 < (p.gates ++ q.gates).length
    have := a.used
    rw [List.length_append];omega
  · rw [sumAppend] at v
    have r := (sumErase u).symm.trans a.zero
    have s := (sumErase w).symm.trans b.zero
    change xx S = 0
    rw [v];bv_decide
  · rw [List.length_append,List.length_erase_of_mem u,List.length_erase_of_mem w] at l
    have h := List.length_pos_of_mem u
    have j := List.length_pos_of_mem w
    have y := a.cost
    have z := b.cost
    change S.length ≤ (p.gates ++ q.gates).length + 2
    rw [List.length_append];omega
  intro f
  change parity f S = parity f ((p.gates ++ q.gates).flatMap eqn)
  rw [t,parity_append,List.flatMap_append,parity_append,← a.parityEq,← b.parityEq,
    testErase f u,testErase f w]
  bv_decide

end MC.Pieces
