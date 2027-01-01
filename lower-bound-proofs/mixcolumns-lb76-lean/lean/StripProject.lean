import CutTotal
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
variable {i j : Nat} {x : Mask} {A B : Board} {I J : Word} {Q D : List Gate}

-- For each output position we inspect only the diagonal and its predecessor.
-- At position 0 even the predecessor is discarded.
def mask (j : Nat) : Mask := if j = 0 then stripe j else stripe j ||| stripe (prev j)
def freePos (i : Nat) := i == 0 || i == 3
def paidMask (j : Nat) := mask j &&& ~~~(stripe 0 ||| stripe 3)
def lift (s : Mask) (A : Board) := A.map fun p => (p.1 &&& s,p.2)

theorem pullLift (s : Mask) (A : Board) (n : Nat) :
    pull (lift s A) n = if s.getLsbD n then pull A n else 0 := by
  induction A with
  | nil => simp [pull,lift]
  | cons a B ih =>
    change (if (a.1 &&& s).getLsbD n then a.2 else 0) ^^^ pull (lift s B) n = _
    rw [BitVec.getLsbD_and,ih];cases s.getLsbD n <;> simp [pull]

/-- Changing the input coordinates can identify distinct sources. The second
merge below pays for combining the right labels of all such collisions. -/
theorem trim (wf : containsAll J Q) (out : primary (col j) ⊆ Q.map val ++ J) :
    ∃ B D, Factor (J.map fun x => x &&& mask j) (side (col j)) (lift (mask j) (col j)) B D ∧
      (primary B).Nodup ∧ D.length + B.length ≤ Q.length + 4 := by
  obtain ⟨A,E,f,_,d⟩ := factor wf out
  have g : Factor (J.map fun x => x &&& mask j) (side (col j))
      (lift (mask j) (col j)) (lift (mask j) A) E := by
    refine ⟨fun i => by rw [pullLift,pullLift,f.mat],?_,f.run,?_⟩
    · intro x m
      obtain ⟨p,u,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,v,rfl⟩ := List.mem_map.mp u
      exact List.mem_map.mpr ⟨w.1,f.src (List.mem_map_of_mem (f:=Prod.fst) v),rfl⟩
    · rw [side,lift,List.map_map];exact f.out
  obtain ⟨B,D,h,n,b⟩ := unique g
  rw [lift,List.length_map] at b
  rw [show (col j).length = 4 from rfl] at d
  exact ⟨B,D,h,n,by omega⟩

theorem access : ∀ j ∈ positions,
    view j j (lift (mask j) (col j)) = sameBit ∧
    (j ≠ 0 → view (prev j) j (lift (mask j) (col j)) = nextBit) ∧
    (mask j &&& (stripe 0 ||| stripe 3)) &&& (if j < 2 then stripe 0 else stripe 3)
        = mask j &&& (stripe 0 ||| stripe 3) ∧
    ∀ i ∈ positions, (stripe i &&& mask j = stripe i ∨ stripe i &&& mask j = 0) ∧
      (freePos i = false → stripe i &&& (stripe 0 ||| stripe 3) = 0) := by native_decide

theorem vanish (u : i ∈ positions) (v : x &&& stripe i = 0) : nib i x = 0 := by
  have w := List.mem_range.mp u
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  unfold nib stripe at *
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_decide

theorem restriction (a : j ∈ positions) (u : i ∈ positions) (x : Mask) :
    nib i (x &&& mask j) ≠ 0 → nib i (x &&& mask j) = nib i x := by
  intro h
  rcases ((access _ a).2.2.2 _ u).1 with e|e
  · have w : ((x &&& mask j) ^^^ x) &&& stripe i = 0 := by bv_decide
    have t := vanish u w
    rw [nibXor] at t;bv_decide
  exact (h (vanish u (by bv_decide))).elim

def Permits (I J : Word) (j : Nat) :=
  ∀ x ∈ J, x ∈ I ∨ x &&& paidMask j = 0

theorem allowedSource (h : j ∈ positions) (q : Permits I J j) (p : ∀ x ∈ I, Pure x)
    (m : x ∈ J.map fun z => z &&& mask j) :
    Pure x ∧ ∀ i ∈ positions, freePos i = false → inside (nib i x) (book i I) := by
  obtain ⟨z,v,rfl⟩ := List.mem_map.mp m
  rcases q z v with u|w
  · constructor
    · intro i a b
      have e := p _ u i a (by rw [← restriction h a z b];exact b)
      unfold localTo at *;bv_decide
    intro i a _
    by_cases b : nib i (z &&& mask j) = 0
    · rw [b];unfold inside;rw [show flag 0 = 0 by decide];simp
    rw [restriction h a z b];exact booked i u
  unfold paidMask at w
  have one := (access _ h).2.2.1
  have t : (z &&& mask j) &&& (if j < 2 then stripe 0 else stripe 3) = z &&& mask j := by
    generalize (if j < 2 then stripe 0 else stripe 3) = s at *
    bv_decide
  constructor
  · intro i u b
    have g := ((access _ h).2.2.2 i u).1
    have cases8 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by
      have k := List.mem_range.mp u;omega
    unfold localTo
    generalize z &&& mask j = y at *
    clear g one w
    split at t <;> rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold nib stripe at * <;> bv_decide
  intro i u b
  have e := ((access _ h).2.2.2 _ u).2 b
  have k : (z &&& mask j) &&& stripe i = 0 := by bv_decide
  rw [vanish u k];unfold inside;rw [show flag 0 = 0 by decide];simp
end MC.Cut.Strip
