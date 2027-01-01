import PieceJoint

namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 5600000
set_option maxRecDepth 7000
variable {t : Bool} {D : Test} {U W : Word} {F T L : Program} {B : Blocks}

theorem byVertex (v : Valid B) (s : words B ⊆ core t) {x : Mask} (i : x ∈ core t) :
    selected t B (originKey t x) = (words B).count x := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    obtain ⟨a,k,w,j⟩ := cut v s
    rw [wordsCons,List.count_append,a.nd.count,← ih w j]
    unfold selected
    rw [List.filter_cons,boundaryRead a.nd k a.zero i]
    by_cases f : x ∈ p.word <;> simp [f,Nat.add_comm]

theorem marked (q : Duality t F T U) (a : Additive D)
    (r : Partition L (exposed t D) B) (j : L.Sublist F) (x : Mask)
    (i : x ∈ core (!t) ∨ x ∈ helpers (!t) T ∨ 0 < Dual.weight (!t) T x) :
    selected t B x = (D x).toNat := by
  have k := (jointRead q a r j).2
  rcases i with h|h|h
  · have z : (core (!t)).all ((core t).map (originKey t)).contains := by
      cases t <;> native_decide
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp z x h))
    have u : words B ⊆ core t := fun _ h => (List.mem_filter.mp (r.onWords.mem_iff.mp h)).1
    have d : (exposed t D).Nodup := r.onWords.nodup_iff.mp r.valid.2
    rw [byVertex r.valid u m,r.onWords.count_eq,d.count]
    cases e : D (originKey t y) <;> simp [exposed,support,m,e]
  · exact k x (q.used h)
  exact k x (List.count_pos_iff.mp (by rw [q.count];exact h))

structure Response (t : Bool) (F T : Program) (D : Test) (L : Program) (B : Blocks) : Prop where
  chosen : L.Sublist F
  measure : L.length = mass (!t) T D
  showSet : Shows L (exposed t D)
  estimate : Estimate L (exposed t D) B
  pieces : ∀ p ∈ B, 0 < p.word.length ∧
    (exposed t (signal t p.word)).Perm p.word ∧ mass (!t) T (signal t p.word) = p.gates.length
  joint : ∀ x, x ∈ core (!t) ∨ x ∈ helpers (!t) T ∨ 0 < Dual.weight (!t) T x →
    selected t B x = (D x).toNat
  compressed : (exposed t D).length ≤ L.length + 2*(best B).length
  count : B.length ≤ 8
  proper : (exposed t D).length < 64 → B.length ≤ 7
  equality : (exposed t D).length = L.length + 16 ↔
    B.length = 8 ∧ ∀ p ∈ B, efficient p = true
  sites : (atoms B).length ≤ (available t (exposed t D)).length

theorem response (q : Duality t F T U) (a : Additive D) :
    ∃ L B, Response t F T D L B := by
  obtain ⟨L,j,l,d⟩ := responds q a
  have v : (core t).Nodup := by cases t <;> native_decide
  have n : (exposed t D).Nodup := by unfold exposed support;exact v.filter _
  have s : exposed t D ⊆ core t := fun _ m => (List.mem_filter.mp m).1
  obtain ⟨B,e⟩ := stability n s d
  have r := e.split
  have y := (jointRead q a r j).1
  have u : ∀ p ∈ B, 0 < p.word.length := fun _ m => (y _ m).1
  have w : (active B).length = B.length := by
    rw [active,List.length_map,show positive B = B by
      exact List.filter_eq_self.mpr (fun _ i => decide_eq_true (u _ i))]
  obtain ⟨_,b,_,h⟩ := capacity r s
  rw [w] at b h
  refine ⟨L,B,j,l,d,e,y,marked q a r j,(reserved r s).1,b,h,allEight r s u,?_⟩
  exact pack r.valid (t := t) (fun _ i => s (r.onWords.mem_iff.mp i)) r.onWords.subset

#print axioms MC.Pieces.response
end MC.Pieces
