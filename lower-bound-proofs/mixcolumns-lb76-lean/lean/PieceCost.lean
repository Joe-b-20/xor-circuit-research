import PieceEight
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4100000
set_option maxRecDepth 6500
variable {t : Bool} {W : Word} {L : Program} {B : Blocks}

def positive (B : Blocks) := B.filter fun p => 0 < p.word.length
def active (B : Blocks) := (positive B).map Piece.word

theorem nonemptyPart (B : Blocks) :
    (active B).flatten = words B ∧ (gates (positive B)).length ≤ (gates B).length := by
  induction B with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons p B ih =>
    rw [wordsCons,gatesCons,List.length_append]
    by_cases m : 0 < p.word.length
    · have e : positive (p::B) = p::positive B := by simp [positive,m]
      rw [show active (p::B) = p.word::active B by rw [active,e];rfl,e,
        List.flatten_cons,ih.1,gatesCons,List.length_append]
      exact ⟨rfl,by omega⟩
    have e : positive (p::B) = positive B := by simp [positive,m]
    rw [show active (p::B) = active B by rw [active,e];rfl,e,ih.1,
      List.eq_nil_of_length_eq_zero (show p.word.length = 0 by omega),List.nil_append]
    exact ⟨rfl,by omega⟩

theorem activeFree (v : Valid B) (s : words B ⊆ core t) : Free t (active B) := by
  refine ⟨by rw [(nonemptyPart B).1];exact v.2,by rw [(nonemptyPart B).1];exact s,?_⟩
  intro w m
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨m,e⟩ := List.mem_filter.mp i
  exact ⟨(v.1 _ m).zero,of_decide_eq_true e⟩

theorem activeCost (v : Valid B) :
    (words B).length ≤ (gates B).length + 2*(active B).length := by
  have k := blockCost (B := positive B) (fun p i => v.1 _ (List.mem_filter.mp i).1)
  have eq : words (positive B) = words B := by
    rw [← (nonemptyPart B).1,active];rfl
  rw [eq] at k
  have q := (nonemptyPart B).2
  rw [active,List.length_map]
  omega

theorem capacity (d : Partition L W B) (s : W ⊆ core t) :
    Free t (active B) ∧ (active B).length ≤ 8 ∧
    W.length ≤ L.length + 2*(active B).length ∧
    (W.length < 64 → (active B).length ≤ 7) := by
  have u := activeFree d.valid (t := t) (fun _ m => s (d.onWords.mem_iff.mp m))
  have k := activeCost d.valid
  rw [d.onWords.length_eq,d.onGates.length_eq] at k
  exact ⟨u,eight u,k,fun h => seven u (by rw [(nonemptyPart B).1,d.onWords.length_eq];exact h)⟩

theorem slackBound (n : W.Nodup) (s : W ⊆ core t) (d : Shows L W) :
    W.length ≤ L.length + 16 ∧ (W.length < 64 → W.length ≤ L.length + 14) := by
  obtain ⟨B,r⟩ := decompose n d
  obtain ⟨_,k,y,z⟩ := capacity r s
  omega

/-- Each disjoint zero-sum set available outside W reserves another two gates. -/
theorem outside {R : Family} (n : (W ++ R.flatten).Nodup) (s : W ⊆ core t)
    (r : Free t R) (d : Shows L W) :
    W.length + 2*R.length ≤ L.length + 16 := by
  obtain ⟨B,q⟩ := decompose (List.nodup_append.mp n).1 d
  obtain ⟨u,_,y,_⟩ := capacity q s
  have j := eight (u.join r (by
    rw [(nonemptyPart B).1]
    exact (q.onWords.append_right _).nodup_iff.mpr n))
  rw [List.length_append] at j
  omega

def Minimal (W : Word) : Prop :=
  ∀ R : Word, R.Nodup → R ⊆ W → xx R = 0 → 0 < R.length → W.length ≤ R.length

theorem includedGates {p : Piece} (m : p ∈ B) : p.gates.Sublist (gates B) := by
  obtain ⟨A,C,rfl⟩ := List.mem_iff_append.mp m
  rw [gates,List.flatMap_append,List.flatMap_cons]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

theorem minimalCost (n : W.Nodup) (d : Shows L W) (v : Minimal W) :
    W.length ≤ L.length + 2 := by
  by_cases l : 0 < W.length
  · obtain ⟨B,q⟩ := decompose n d
    obtain ⟨x,m⟩ := List.exists_mem_of_length_pos l
    obtain ⟨p,i,h⟩ := List.mem_flatMap.mp (q.onWords.mem_iff.mpr m)
    have a := q.valid.1 _ i
    have r := v _ a.nd (q.inside i).1 a.zero (List.length_pos_of_mem h)
    have b := (includedGates i).length_le
    rw [q.onGates.length_eq] at b
    have := a.cost
    omega
  omega

#print axioms MC.Pieces.slackBound
#print axioms MC.Pieces.outside
#print axioms MC.Pieces.minimalCost
end MC.Pieces
