import PieceBoundary
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
variable {t : Bool} {L : Program} {W : Word} {B : Blocks}

def atoms (B : Blocks) := B.filter atom
def rest (B : Blocks) := B.filter fun p => !atom p
def Tight (B : Blocks) : Prop := ∀ p ∈ B, atom p = true

theorem cut {B : Blocks} {p : Piece} (v : Valid (p::B)) (s : words (p::B) ⊆ core t) :
    Good p ∧ p.word ⊆ core t ∧ Valid B ∧ words B ⊆ core t := by
  have d := v.2
  rw [wordsCons] at d s
  obtain ⟨i,j⟩ := List.append_subset.mp s
  exact ⟨v.1 _ List.mem_cons_self,i,⟨fun _ m => v.1 _ (List.mem_cons_of_mem _ m),
    (List.nodup_append.mp d).2.1⟩,j⟩

theorem addCosts (v : Valid B) (s : words B ⊆ core t) :
    (gates B).length = 4*(atoms B).length + (gates (rest B)).length ∧
    (words B).length = 6*(atoms B).length + (words (rest B)).length ∧
    3*(words (rest B)).length ≤ 4*(gates (rest B)).length := by
  induction B with
  | nil => exact ⟨rfl,rfl,Nat.le_refl 0⟩
  | cons p B ih =>
    obtain ⟨a,i,w,j⟩ := cut v s
    specialize ih w j
    rw [gatesCons,wordsCons,List.length_append,List.length_append]
    cases e : atom p
    · have r := (bounds a i).2.1 e
      rw [show atoms (p::B) = atoms B by simp [atoms,e],
        show rest (p::B) = p::rest B by simp [rest,e],
        gatesCons,wordsCons,List.length_append,List.length_append]
      omega
    obtain ⟨k,b⟩ := atomCounts e
    rw [show atoms (p::B) = p::atoms B by simp [atoms,e],
      show rest (p::B) = rest B by simp [rest,e],List.length_cons]
    omega

theorem equality (v : Valid B) (s : words B ⊆ core t) :
    2*(words B).length ≤ 3*(gates B).length ∧
      (2*(words B).length = 3*(gates B).length ↔ Tight B) := by
  induction B with
  | nil => exact ⟨Nat.le_refl 0,⟨fun _ _ m => False.elim (List.not_mem_nil m),fun _ => rfl⟩⟩
  | cons p B ih =>
    obtain ⟨a,i,w,j⟩ := cut v s
    obtain ⟨l,_,r⟩ := bounds a i
    obtain ⟨k,u⟩ := ih w j
    rw [wordsCons,gatesCons,List.length_append,List.length_append]
    refine ⟨by omega,?_⟩
    have h : Tight (p::B) ↔ atom p = true ∧ Tight B := by simp [Tight]
    rw [h,← r,← u];omega

theorem blockCost (v : ∀ p ∈ B, Good p) :
    (words B).length ≤ (gates B).length + 2*B.length := by
  induction B with
  | nil => exact Nat.le_refl 0
  | cons p B ih =>
    have a := (v p List.mem_cons_self).cost
    specialize ih (fun _ i => v _ (List.mem_cons_of_mem _ i))
    rw [wordsCons,gatesCons,List.length_append,List.length_append,List.length_cons];omega

def distance (L : Program) (W : Word) := 3*L.length - 2*W.length

structure Estimate (L : Program) (W : Word) (B : Blocks) : Prop where
  split : Partition L W B
  base : 2*W.length ≤ 3*L.length
  exactCase : 2*W.length = 3*L.length ↔ Tight B
  force : 3*W.length ≤ 4*L.length + 2*(atoms B).length
  gateLoss : (gates (rest B)).length ≤ 3*distance L W
  signalLoss : (words (rest B)).length ≤ 4*distance L W
  size : W.length ≤ L.length + 2*B.length

/-- The selected equations may come from any program, at any depth. -/
theorem stability (n : W.Nodup) (s : W ⊆ core t) (d : Shows L W) :
    ∃ B, Estimate L W B := by
  obtain ⟨B,x⟩ := decompose n d
  have sub : words B ⊆ core t := fun _ i => s (x.onWords.mem_iff.mp i)
  obtain ⟨k,e⟩ := equality x.valid sub
  have r := addCosts x.valid sub
  have q := blockCost x.valid.1
  rw [x.onGates.length_eq,x.onWords.length_eq] at k e r q
  exact ⟨B,x,k,e,by omega,by unfold distance;omega,by unfold distance;omega,q⟩

theorem fourBlocks (n : W.Nodup) (s : W ⊆ core t) (d : Shows L W) :
    2*W.length = 3*L.length ↔ ∃ B, Partition L W B ∧ Tight B := by
  constructor
  · intro e
    obtain ⟨B,x⟩ := stability n s d
    exact ⟨B,x.split,x.exactCase.mp e⟩
  rintro ⟨B,x,a⟩
  have sub : words B ⊆ core t := fun _ i => s (x.onWords.mem_iff.mp i)
  have e := (equality x.valid sub).2.mpr a
  rw [x.onGates.length_eq,x.onWords.length_eq] at e
  exact e

#print axioms MC.Pieces.stability
#print axioms MC.Pieces.fourBlocks
end MC.Pieces
