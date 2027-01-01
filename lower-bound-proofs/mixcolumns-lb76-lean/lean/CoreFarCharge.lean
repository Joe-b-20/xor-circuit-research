import CoreShort
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 5000000
noncomputable section
open Classical
variable {gs : List Gate} {h i : Mask}

structure Outer (gs : List Gate) : Prop where
  c : Top gs
  l : Least gs.length

theorem farOne (s : Outer gs) : (far gs).length = 1 := oneFar s.c s.l

def fine (r k f : Nat) : Int :=
  if r ≠ 0 then 0 else if k = 0 ∨ (k = 1 ∧ f = 0) then 6 else if f = 0 then 4 else if k = 1 then 2 else 0

def bill6 (r k f : Nat) : Int :=
  if r ≠ 0 then 0 else if k = 0 ∨ (k = 1 ∧ f = 0) then 12 else if f = 0 ∨ k = 1 then 6 else 0

def basic (r _ _ : Nat) : Int := if r ≤ 1 then 2 else 0

theorem rows : ∀ r ∈ List.range 4, ∀ k ∈ List.range 10, ∀ f ∈ List.range 2,
    (0 < r → f = 0) →
    let u := k+f
    2*((r:Int)+u) ≤ 4+2*isFull r u+2*weightedU r u+pairCost k ∧
    4*((r:Int)+u)+fine r k f ≤ 10+2*isFull r u+2*weightedU r u+pairCost k ∧
    6*((r:Int)+u)+2*PrivateHelper.eligible r u+bill6 r k f ≤ 18+3*weightedU r u+pairCost k ∧
    4*((r:Int)+u)+basic r k f ≤ 10+2*isFull r u+2*weightedU r u+2*pairCost k ∧
    0 ≤ basic r k f ∧ 0 ≤ fine r k f ∧ 0 ≤ bill6 r k f := by decide +kernel

def amt (gs : List Gate) (h : Mask) (funct : Nat → Nat → Nat → Int) :=
  funct (rCount true gs h) (patch gs h).length (longAt gs h).length

theorem payments (s : Outer gs) {H : Word} (d : H.Nodup) (sub : H ⊆ helpers true gs) :
    let N := ((allContacts true gs H).length:Int)
    let F := total true gs H isFull
    let Z := total true gs H weightedU
    let O := total true gs H PrivateHelper.eligible
    let K := ((packOn true gs H (close gs)).length:Int)
    let A := 10*(H.length:Int)+2*F+2*Z+K-4*N
    let B := 18*(H.length:Int)+3*Z+K-6*N-2*O
    2*N ≤ 4*(H.length:Int)+2*F+2*Z+K ∧ 0 ≤ A ∧ 0 ≤ B ∧
    (∀ h ∈ H, amt gs h fine ≤ A ∧ amt gs h bill6 ≤ B ∧ amt gs h basic ≤ A+K) ∧
    (∀ h ∈ H, ∀ i ∈ H, h ≠ i → amt gs h fine + amt gs i fine ≤ A ∧
        amt gs h bill6 + amt gs i bill6 ≤ B ∧ amt gs h basic + amt gs i basic ≤ A+K) := by
  induction H with
  | nil =>
    simp only [total,allContacts,packOn,List.flatMap_nil,List.map_nil,List.sum_nil,List.length_nil,
      List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  | cons h H ih =>
    obtain ⟨m,sub⟩ := List.cons_subset.mp sub
    specialize ih (List.nodup_cons.mp d).2 sub
    have u : rCount true gs h ≤ 3 := (repLimit s.c.ok.1 s.c.fr m).1
    have k : (patch gs h).length ≤ (close gs).length := List.length_filter_le _ _
    have f : (longAt gs h).length ≤ (far gs).length := List.length_filter_le _ _
    have w := partition gs
    have hi := (ledger s.c s.l).hi
    have lo := farOne s
    have v := splitPatch gs h
    have p := rows (rCount true gs h) (List.mem_range.mpr (by omega))
      (patch gs h).length (List.mem_range.mpr (by omega))
      (longAt gs h).length (List.mem_range.mpr (by omega)) (by
        intro a
        have e : uCount true gs h ≤ (patch gs h).length := (relation h).2 a
        omega)
    simp only at p
    rw [v] at p
    simp only [patch,pairCost,rCount,uCount] at p
    simp only [amt,allContacts,packOn,total_cons,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,orderSize,rCount,uCount,patch] at ih ⊢
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · intro x i
      rcases List.mem_cons.mp i with rfl|i
      · omega
      have := ih.2.2.2.1 _ i;omega
    intro x ix y jy e
    rcases List.mem_cons.mp ix with rfl|i <;> rcases List.mem_cons.mp jy with rfl|j
    · contradiction
    · have := ih.2.2.2.1 _ j;omega
    · have := ih.2.2.2.1 _ i;omega
    have := ih.2.2.2.2 _ i _ j e;omega
end
#print axioms MC.Island.payments
end MC.Island
