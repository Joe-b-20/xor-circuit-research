import PieceMerge

namespace MC.Pieces
open MC.Sharing
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

abbrev Blocks := List Piece
def gates (B : Blocks) := B.flatMap Piece.gates
def words (B : Blocks) := B.flatMap Piece.word
def Valid (B : Blocks) := (∀ p ∈ B, Good p) ∧ (words B).Nodup

theorem gatesCons (p : Piece) (B : Blocks) : gates (p::B) = p.gates ++ gates B := List.flatMap_cons
theorem wordsCons (p : Piece) (B : Blocks) : words (p::B) = p.word ++ words B := List.flatMap_cons

theorem place (B : Blocks) (p : Piece) (v : Valid B) (a : Good p) :
    ∃ C, Valid C ∧ (gates C).Perm (p.gates ++ gates B) := by
  by_cases nd : (p.word ++ words B).Nodup
  · refine ⟨p::B,⟨?_,by rw [wordsCons];exact nd⟩,by rw [gatesCons]⟩
    intro q i
    rcases List.mem_cons.mp i with rfl|j
    · exact a
    exact v.1 q j
  have overlap : ∃ x ∈ p.word, x ∈ words B := by
    apply Classical.byContradiction
    intro no
    exact nd (List.nodup_append.mpr ⟨a.nd,v.2,fun x i y j e => no ⟨x,i,e.symm ▸ j⟩⟩)
  obtain ⟨x,i,u⟩ := overlap
  obtain ⟨q,m,j⟩ := List.mem_flatMap.mp u
  obtain ⟨r,b,k⟩ := join a (v.1 _ m) i j
  have z := List.perm_cons_erase m
  have s : (words B).Perm (q.word ++ words (B.erase q)) :=
    List.Perm.flatMap_right Piece.word z
  have h : Valid (B.erase q) :=
    ⟨fun _ f => v.1 _ (List.mem_of_mem_erase f),
      (List.nodup_append.mp (s.nodup_iff.mp v.2)).2.1⟩
  obtain ⟨C,n,e⟩ := place (B.erase q) r h b
  rw [k,List.append_assoc] at e
  have t : (gates B).Perm (q.gates ++ gates (B.erase q)) :=
    List.Perm.flatMap_right Piece.gates z
  exact ⟨C,n,e.trans (t.symm.append_left _)⟩
termination_by B.length
decreasing_by
  have := List.length_pos_of_mem m
  rw [List.length_erase_of_mem m];omega

theorem assemble (L : Program) : ∃ B, Valid B ∧ (gates B).Perm L := by
  induction L with
  | nil => exact ⟨[],⟨by simp,by simp [words]⟩,.nil⟩
  | cons g L ih =>
    obtain ⟨B,v,r⟩ := ih
    obtain ⟨p,a,m⟩ := single g
    obtain ⟨C,c,t⟩ := place _ p v a
    rw [m,List.singleton_append] at t
    exact ⟨C,c,t.trans (.cons _ r)⟩

theorem eval (B : Blocks) (v : ∀ p ∈ B, Good p) (f : BitTest) :
    parity f (words B) = parity f ((gates B).flatMap eqn) := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    rw [wordsCons,gatesCons,List.flatMap_append,parity_append,parity_append,
      (v _ List.mem_cons_self).parityEq f,ih (fun q i => v q (List.mem_cons_of_mem _ i))]

theorem evalOne {W : Word} (n : W.Nodup) (x : Mask) :
    parity (fun y => x == y) W = W.contains x := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    obtain ⟨i,d⟩ := List.nodup_cons.mp n
    change ((x == a) ^^ parity (fun y => x == y) W) = _
    rw [ih d]
    by_cases j : x = a
    · subst x;simp [i]
    simp [j,beq_eq_false_iff_ne.mpr j]

theorem same {A B : Word} (a : A.Nodup) (b : B.Nodup)
    (v : ∀ x, A.contains x = B.contains x) : A.Perm B := by
  apply List.perm_iff_count.mpr
  intro x
  have e : x ∈ A ↔ x ∈ B := by rw [← List.contains_iff_mem,v,List.contains_iff_mem]
  rw [a.count,b.count];simp only [e]

structure Partition (L : Program) (W : Word) (B : Blocks) : Prop where
  valid : Valid B
  onGates : (gates B).Perm L
  onWords : (words B).Perm W

theorem decompose {L : Program} {W : Word} (n : W.Nodup) (d : Shows L W) :
    ∃ B, Partition L W B := by
  obtain ⟨B,v,g⟩ := assemble L
  refine ⟨B,v,g,same v.2 n ?_⟩
  intro x
  rw [← evalOne v.2,eval B v.1,parity_perm (g.flatMap_right eqn)]
  exact d x

theorem Good.shows {p : Piece} (a : Good p) : Shows p.gates p.word := by
  intro x
  rw [fires,← a.parityEq,evalOne a.nd]

theorem Partition.inside {L : Program} {W : Word} {B : Blocks} (d : Partition L W B)
    {p : Piece} (m : p ∈ B) : p.word ⊆ W ∧ p.gates ⊆ L :=
  ⟨fun _ i => d.onWords.mem_iff.mp (List.mem_flatMap.mpr ⟨_,m,i⟩),
   fun _ i => d.onGates.mem_iff.mp (List.mem_flatMap.mpr ⟨_,m,i⟩)⟩

#print axioms MC.Pieces.decompose
end MC.Pieces
