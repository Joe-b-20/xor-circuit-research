import PieceCost
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
variable {t : Bool} {B : Blocks} {L : Program} {W : Word}

def efficient (p : Piece) := p.word.length == p.gates.length+2
def best (B : Blocks) := B.filter efficient

theorem efficientCost (v : Valid B) (s : words B ⊆ core t) :
    (words B).length ≤ (gates B).length + 2*(best B).length ∧
    ((words B).length = (gates B).length + 2*B.length ↔ ∀ p ∈ B, efficient p = true) := by
  induction B with
  | nil => simp [words,gates,best]
  | cons p B ih =>
    obtain ⟨a,i,w,j⟩ := cut v s
    obtain ⟨b,c⟩ := ih w j
    have k := a.cost
    have y := blockCost w.1
    have z := evenProgram a i
    have r := evenWord i a.zero
    rw [wordsCons,gatesCons,List.length_append,List.length_append,List.length_cons]
    constructor
    · cases e : efficient p
      · rw [show best (p::B) = best B by simp [best,e]]
        simp only [efficient,beq_eq_false_iff_ne] at e
        omega
      rw [show best (p::B) = p::best B by simp [best,e],List.length_cons];omega
    rw [List.forall_mem_cons,← c]
    simp only [efficient,beq_iff_eq]
    omega

theorem bestSub (B : Blocks) : (best B).Sublist (positive B) := by
  induction B with
  | nil => exact .slnil
  | cons p B ih =>
    by_cases e : efficient p = true
    · have h : 0 < p.word.length := by
        simp only [efficient,beq_iff_eq] at e;omega
      rw [show best (p::B) = p::best B by simp [best,e],
        show positive (p::B) = p::positive B by simp [positive,h]]
      exact ih.cons₂ _
    rw [show best (p::B) = best B by simp [best,e]]
    by_cases h : 0 < p.word.length
    · rw [show positive (p::B) = p::positive B by simp [positive,h]]
      exact ih.cons _
    rw [show positive (p::B) = positive B by simp [positive,h]];exact ih

theorem reserved (d : Partition L W B) (s : W ⊆ core t) :
    W.length ≤ L.length + 2*(best B).length ∧
    (best B).length ≤ (active B).length ∧ (active B).length ≤ 8 := by
  have a := (efficientCost d.valid (t := t) (fun _ i => s (d.onWords.mem_iff.mp i))).1
  rw [d.onWords.length_eq,d.onGates.length_eq] at a
  exact ⟨a,by rw [active,List.length_map];exact (bestSub B).length_le,(capacity d s).2.1⟩

theorem allEight (d : Partition L W B) (s : W ⊆ core t)
    (u : ∀ p ∈ B, 0 < p.word.length) :
    W.length = L.length + 16 ↔ B.length = 8 ∧ ∀ p ∈ B, efficient p = true := by
  have eq := (efficientCost d.valid (t := t) (fun _ i => s (d.onWords.mem_iff.mp i))).2
  have z := blockCost d.valid.1
  rw [d.onWords.length_eq,d.onGates.length_eq] at eq z
  have r := (capacity d s).2.1
  have e : positive B = B := List.filter_eq_self.mpr (fun _ i => decide_eq_true (u _ i))
  rw [active,e,List.length_map] at r
  rw [← eq];omega

#print axioms MC.Pieces.reserved
#print axioms MC.Pieces.allEight
end MC.Pieces
