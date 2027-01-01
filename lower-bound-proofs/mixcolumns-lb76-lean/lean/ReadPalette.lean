import PaletteWeight
namespace MC.Cut.Strip.Fold.Triad.Exterior.Palette.Spare
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- The maximal histories are represented by 5 additional nontrivial
signatures. Completeness of this list follows from checking every merge. -/
def chooseN : Nat → List Nib → List (List Nib)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, r::T => ((chooseN n T).map (r :: ·)) ++ chooseN (n+1) T

def extensions : List (List Nib) :=
  ((chooseN 5 [3,5,6,7,9,10,11,12,13,14,15]).map (· ++ cheap)).filter valid

def covered (U : List Nib) : Bool := extensions.any fun D => U.all D.contains

def test : Nat → List Nib → List Nib → Bool
  | 0, _, U => covered U
  | n+1,T,U => covered U &&
      (uniq T).all (fun a =>
        let L := T.erase a
        (uniq L).all (fun b =>
          if a.toNat ≤ b.toNat then
            let c := a ^^^ b
            let M := L.erase b
            test n (if c = 0 then M else c::M) (c::U)
          else true))

theorem checkedAll : test 8 init cheap := by native_decide

variable {T U V A B D : List Nib} {a b r : Nib} {n : Nat}

theorem descendOrdered (p : (a::b::B).Perm A) (h : test (n+1) A D)
    (le : a.toNat ≤ b.toNat) :
    ∃ A', (if a ^^^ b = 0 then B else (a ^^^ b)::B).Perm A' ∧
      test n A' ((a ^^^ b)::D) := by
  have ha := mem_uniq.mpr (p.mem_iff.mp List.mem_cons_self)
  have q := p.erase a
  rw [List.erase_cons_head] at q
  have hb := mem_uniq.mpr (q.mem_iff.mp List.mem_cons_self)
  have v := q.erase b
  rw [List.erase_cons_head] at v
  rw [test, Bool.and_eq_true] at h
  have hk := List.all_eq_true.mp (List.all_eq_true.mp h.2 a ha) b hb
  dsimp only at hk
  rw [if_pos le] at hk
  refine ⟨_, ?_, hk⟩
  split
  · exact v
  · exact v.cons _

theorem descend (p : (a::b::B).Perm A) (h : test (n+1) A D) :
    ∃ A', (if a ^^^ b = 0 then B else (a ^^^ b)::B).Perm A' ∧
      test n A' ((a ^^^ b)::D) := by
  rcases Nat.le_total a.toNat b.toNat with le | le
  · exact descendOrdered p h le
  · have q := descendOrdered ((List.Perm.swap a b _).trans p) h le
    rw [BitVec.xor_comm b a] at q
    exact q

/-- Witness a tested node. Arbitrary reorderings and zero tokens are harmless.
The tested history D covers the visible signatures U and all active tokens. -/
def Good (T U : List Nib) : Prop :=
  ∃ n A D, (norm T).Perm A ∧ A.length ≤ n ∧ T ⊆ D ∧ U ⊆ D ∧ cheap ⊆ D ∧ test n A D

theorem good {T U} (p : Reach T U) : Good T U := by
  induction p with
  | start => exact ⟨8, init, cheap, by decide, by decide, by decide, by decide, by decide, checkedAll⟩
  | @perm T U V _ t ih =>
    obtain ⟨n,A,D,p,h,td,ud,cd,k⟩ := ih
    exact ⟨n,A,D,(t.symm.filter _).trans p,h,fun _ m => td (t.mem_iff.mpr m),ud,cd,k⟩
  | @drop T U _ ih =>
    obtain ⟨n,A,D,p,h,td,ud,cd,k⟩ := ih
    rw [norm_cons, if_pos rfl] at p
    exact ⟨n,A,D,p,h,fun _ m => td (List.mem_cons_of_mem _ m),ud,cd,k⟩
  | @weaken T U V _ s ih =>
    obtain ⟨n,A,D,p,h,td,ud,cd,k⟩ := ih
    exact ⟨n,A,D,p,h,td,fun _ m => ud (s m),cd,k⟩
  | @merge a b T U _ ih =>
    obtain ⟨n,A,D,p,h,td,ud,cd,k⟩ := ih
    have ha : a ∈ D := td List.mem_cons_self
    have hb : b ∈ D := td (List.mem_cons_of_mem a List.mem_cons_self)
    have ht : T ⊆ D := fun _ m => td (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    rw [norm_cons, norm_cons] at p
    by_cases za : a = 0
    · subst a
      rw [if_pos rfl, ← norm_cons] at p
      rw [show (0 : Nib) ^^^ b = b from BitVec.zero_xor]
      exact ⟨n,A,D,p,h,List.cons_subset.mpr ⟨hb,ht⟩,List.cons_subset.mpr ⟨hb,ud⟩,cd,k⟩
    rw [if_neg za] at p
    by_cases zb : b = 0
    · subst b
      rw [if_pos rfl] at p
      rw [show a ^^^ (0 : Nib) = a from BitVec.xor_zero]
      refine ⟨n,A,D,?_,h,List.cons_subset.mpr ⟨ha,ht⟩,List.cons_subset.mpr ⟨ha,ud⟩,cd,k⟩
      rw [norm_cons, if_neg za]
      exact p
    rw [if_neg zb] at p
    have len := p.length_eq
    simp only [List.length_cons] at len
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨A',p',k'⟩ := descend p k
      rw [← norm_cons] at p'
      refine ⟨n,A',_,p',?_,List.cons_subset_cons _ ht,List.cons_subset_cons _ ud,
        fun _ m => List.mem_cons_of_mem _ (cd m),k'⟩
      rw [← p'.length_eq, norm_cons]
      split
      · omega
      · rw [List.length_cons]
        omega

theorem seen (p : Reach T U) :
    ∃ D, U ⊆ uniq D ∧ cheap ⊆ uniq D ∧ covered D := by
  obtain ⟨n,A,D,_,_,_,ud,cd,k⟩ := good p
  refine ⟨D,fun _ h => mem_uniq.mpr (ud h),fun _ h => mem_uniq.mpr (cd h),?_⟩
  cases n with
  | zero => exact k
  | succ n =>
    rw [test, Bool.and_eq_true] at k
    exact k.1

theorem extend (p : Reach T U) : ∃ D ∈ extensions, U ⊆ D := by
  obtain ⟨D,z,_,h⟩ := seen p
  obtain ⟨V,k,m⟩ := List.any_eq_true.mp h
  exact ⟨V,k,fun _ t => List.contains_iff_mem.mp (List.all_eq_true.mp m _ (mem_uniq.mp (z t)))⟩

#print axioms extend
end MC.Cut.Strip.Fold.Triad.Exterior.Palette.Spare
