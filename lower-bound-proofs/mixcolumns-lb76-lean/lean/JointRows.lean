import StripResult
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {I J : Word} {A B : Board} {D Q : List Gate} {j : Nat}
def special (j : Nat) := j = 1 ∨ j = 4
instance (j : Nat) : Decidable (special j) := inferInstanceAs (Decidable (j = 1 ∨ j = 4))
theorem here (s : special j) : j ∈ positions := by rcases s with rfl|rfl <;> decide
theorem freeAt (s : special j) : dropHigh j ∧ paidMask j = stripe j ∧ freePos (prev j) := by
  rcases s with rfl|rfl <;> decide

-- Reading a row of the matrix represented by a list of rank-one terms.
def rowAt (A : Board) (i : Nat) := pull (flip A) i

theorem swapBit (A : Board) (i n : Nat) :
    (rowAt A i).getLsbD n = (pull A n).getLsbD i := by
  induction A with
  | nil => simp [rowAt,Reverse.flip,pull]
  | cons p A ih =>
    change ((if p.2.getLsbD i then p.1 else 0) ^^^ rowAt A i).getLsbD n =
      ((if p.1.getLsbD n then p.2 else 0) ^^^ pull A n).getLsbD i
    rw [BitVec.getLsbD_xor,BitVec.getLsbD_xor,ih]
    cases h : p.2.getLsbD i <;> cases k : p.1.getLsbD n <;> simp [h,k]

theorem sameRows (h : ∀ n, pull A n = pull B n) (i : Nat) : rowAt A i = rowAt B i := by
  apply BitVec.eq_of_getLsbD_eq
  intro n _
  rw [swapBit,swapBit,h]

theorem samePull (h : ∀ i, rowAt A i = rowAt B i) (n : Nat) : pull A n = pull B n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [← swapBit,← swapBit,h]

theorem rows (s : special j) :
    ∀ x ∈ primary (col j), ∃ i ∈ List.range 32, rowAt (col j) i = x := by
  suffices (primary (col j)).all (fun x => (List.range 32).any (fun i => rowAt (col j) i == x)) by
    simpa only [List.all_eq_true,List.any_eq_true,beq_iff_eq] using this
  rcases s with rfl|rfl <;> native_decide

theorem rowSpan (s : special j) (h : ∀ n, pull (col j) n = pull B n)
    (a : Mask) (L : Word) (m : ∀ x ∈ primary B, x &&& a ∈ sums L) :
    ∀ x ∈ primary (col j), x &&& a ∈ sums L := by
  intro x u
  obtain ⟨i,_,rfl⟩ := rows s x u
  rw [sameRows h]
  clear h
  induction B with
  | nil => exact (show (0 : Mask) &&& a ∈ sums L by simp only [show (0:Mask) &&& a = 0 by bv_decide];exact Innovations.zero _)
  | cons p B ih =>
    have y := ih (fun _ v => m _ (List.mem_cons_of_mem _ v))
    change ((if p.2.getLsbD i then p.1 else 0) ^^^ rowAt B i) &&& a ∈ _
    split
    · rw [show (p.1 ^^^ rowAt B i) &&& a = p.1 &&& a ^^^ (rowAt B i &&& a) by bv_decide]
      exact Innovations.add (m p.1 List.mem_cons_self) y
    simpa using y

def Linear (f : Mask → Mask) := ∀ x y, f (x ^^^ y) = f x ^^^ f y
theorem lin0 {f : Mask → Mask} (l : Linear f) : f 0#32 = 0#32 := by
  simpa only [BitVec.xor_self] using l 0 0

-- Zero-valued terms disappear, even when the right label is nonzero.
def changeBasis (f : Mask → Mask) (A : Board) : Board :=
  (A.filter fun t => f t.1 != 0).map (fun t => (f t.1,t.2))

theorem rowChange {f : Mask → Mask} (l : Linear f) (A : Board) (i : Nat) :
    rowAt (changeBasis f A) i = f (rowAt A i) := by
  induction A with
  | nil => exact (lin0 l).symm
  | cons p A ih =>
    change _ = f ((if p.2.getLsbD i then p.1 else 0) ^^^ rowAt A i)
    rw [l,changeBasis,List.filter_cons]
    split
    · change (if p.2.getLsbD i then f p.1 else 0) ^^^ rowAt (changeBasis f A) i = _
      rw [ih];split <;> simp [lin0 l]
    next z =>
      have b : f p.1 = 0 := Classical.byContradiction fun t => z (bne_iff_ne.mpr t)
      change rowAt (changeBasis f A) i = _
      rw [ih];split <;> simp [b,lin0 l]

theorem changeFactor {f : Mask → Mask} (l : Linear f)
    (h : Factor I J A B D) :
    Factor (I.map f) J (changeBasis f A) (changeBasis f B) D := by
  refine ⟨samePull (fun i => by rw [rowChange l,rowChange l,sameRows h.mat]),?_,h.run,?_⟩
  · intro x m
    obtain ⟨p,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,v,rfl⟩ := List.mem_map.mp u
    exact List.mem_map_of_mem (h.src (List.mem_map_of_mem (f:=Prod.fst) (List.mem_filter.mp v).1))
  intro y m
  obtain ⟨p,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,v,rfl⟩ := List.mem_map.mp u
  exact h.out (List.mem_map.mpr ⟨t,(List.mem_filter.mp v).1,rfl⟩)

theorem shorter {f : Mask → Mask} {x : Mask} (m : x ∈ primary B) (z : f x = 0) :
    (changeBasis f B).length < B.length := by
  obtain ⟨t,u,rfl⟩ := List.mem_map.mp m
  clear m
  rw [changeBasis,List.length_map]
  induction B with
  | nil => contradiction
  | cons p B ih =>
    rw [List.filter_cons,List.length_cons]
    split
    next a =>
      have y := ih ((List.mem_cons.mp u).resolve_left (by
        intro e;subst p;exact bne_iff_ne.mp a z))
      exact Nat.succ_lt_succ y
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)
end MC.Cut.Strip.Joint
