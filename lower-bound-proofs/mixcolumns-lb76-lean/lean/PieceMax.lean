import PieceJoins
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4700000
set_option maxRecDepth 6500
variable {t : Bool} {D : Test} {G : Program} {A B P S : Tests}

theorem markedAppend (A B : Tests) (x : Mask) :
    markedAt (A++B) x = markedAt A x + markedAt B x := by
  simp [markedAt]

theorem replaceOne {f : Test} (v : Colors G D (A++f::B))
    (u : Colors G f P) (m : 1 ≤ P.length) : Colors G D (A++P++B) := by
  constructor
  · intro k i
    rcases List.mem_append.mp i with l|l
    · rcases List.mem_append.mp l with r|r
      · exact v.soundness _ (List.mem_append_left _ r)
      exact u.soundness _ r
    exact v.soundness _ (List.mem_append_right _ (List.mem_cons_of_mem _ l))
  · intro x i
    have e := v.cover _ i
    rw [markedAppend,addMark] at e
    rw [markedAppend,markedAppend,u.cover x i];omega
  have k := v.charge
  simp only [List.length_append,List.length_cons] at k ⊢;omega

theorem rangeColors (ok : Run t G) (v : Colors G D S) : S.length ≤ 8 := by
  have o : Run (!(!t)) G := by simpa using ok
  have q := eight (directFamily o v).1
  rwa [parts,List.length_map] at q

/-- Take the finest partition valid on every wire of this particular program. -/
theorem finest (ok : Run t G) (a : Additive D) :
    ∃ S, Colors G D S ∧ (∀ P, Colors G D P → P.length ≤ S.length) ∧
      ∀ f ∈ S, (inputs.filter f).length ≤ cost G f + 1 := by
  obtain ⟨S,v,h⟩ := maximize (Colors G D) (fun R => (R.length : Int))
    (refineTest ok.1 a) 8 (by
      intro R r;have := rangeColors ok r;dsimp;omega)
  have m (P : Tests) (c : Colors G D P) : P.length ≤ S.length :=
    Int.ofNat_le.mp (h P c)
  refine ⟨S,v,m,?_⟩
  intro f i
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp i
  obtain ⟨P,u⟩ := refineTest ok.1 (v.soundness _ i).1
  have y := u.charge
  by_cases p : 1 ≤ P.length
  · have l := m _ (replaceOne v u p)
    simp only [List.length_append,List.length_cons] at l;omega
  omega

theorem sumOver (S : Tests) (W : Word) :
    (S.map fun f => (W.filter f).length).sum = (W.map (markedAt S)).sum := by
  induction W with
  | nil => simp;induction S <;> simp_all
  | cons x W ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction S with
    | nil => rfl
    | cons f S ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,addMark,ih,List.filter_cons]
      cases h : f x <;> simp <;> omega

theorem inputSum (v : Colors G D S) :
    (S.map fun f => (inputs.filter f).length).sum = (inputs.filter D).length := by
  have key (W : Word) (u : W ⊆ inputs) :
      (W.map (markedAt S)).sum = (W.filter D).length := by
    induction W with
    | nil => rfl
    | cons x W ih =>
      obtain ⟨m,k⟩ := List.cons_subset.mp u
      rw [List.map_cons,List.sum_cons,v.cover x (List.mem_append_right _ m),ih k,List.filter_cons]
      cases h : D x <;> simp [Nat.add_comm]
  rw [sumOver,key _ (List.Subset.refl inputs)]
#print axioms MC.Pieces.finest
end MC.Pieces
