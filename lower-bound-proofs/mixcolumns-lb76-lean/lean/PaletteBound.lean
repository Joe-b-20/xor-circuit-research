import PaletteSearch

namespace MC.Cut.Strip.Fold.Triad.Exterior.Palette
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {T U V A B D : List Nib} {a b r : Nib} {n : Nat}

theorem mem_uniq : a ∈ uniq T ↔ a ∈ T := by
  induction T with
  | nil => simp [uniq]
  | cons b T ih =>
    rw [uniq]
    split
    · rename_i h
      have hb := List.contains_iff_mem.mp h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun m => m.elim (by rintro rfl; exact hb) id⟩
    · rw [List.mem_cons, ih, List.mem_cons]

def norm (T : List Nib) := T.filter (fun a => a != 0)

theorem norm_cons : norm (a::T) = if a = 0 then norm T else a::norm T := by
  unfold norm
  rw [List.filter_cons]
  split
  · rename_i h
    rw [if_neg (bne_iff_ne.mp h)]
  · rename_i h
    rw [if_pos (by exact Classical.byContradiction fun hn => h (bne_iff_ne.mpr hn))]

theorem descendOrdered (p : (a::b::B).Perm A) (h : check (n+1) A D)
    (le : a.toNat ≤ b.toNat) :
    ∃ A', (if a ^^^ b = 0 then B else (a ^^^ b)::B).Perm A' ∧
      check n A' ((a ^^^ b)::D) := by
  have ha := mem_uniq.mpr (p.mem_iff.mp List.mem_cons_self)
  have q := p.erase a
  rw [List.erase_cons_head] at q
  have hb := mem_uniq.mpr (q.mem_iff.mp List.mem_cons_self)
  have v := q.erase b
  rw [List.erase_cons_head] at v
  rw [check, Bool.and_eq_true] at h
  have hk := List.all_eq_true.mp (List.all_eq_true.mp h.2 a ha) b hb
  dsimp only at hk
  rw [if_pos le] at hk
  refine ⟨_, ?_, hk⟩
  split
  · exact v
  · exact v.cons _

theorem descend (p : (a::b::B).Perm A) (h : check (n+1) A D) :
    ∃ A', (if a ^^^ b = 0 then B else (a ^^^ b)::B).Perm A' ∧
      check n A' ((a ^^^ b)::D) := by
  rcases Nat.le_total a.toNat b.toNat with le | le
  · exact descendOrdered p h le
  · have q := descendOrdered ((List.Perm.swap a b _).trans p) h le
    rw [BitVec.xor_comm b a] at q
    exact q

/-- Witness a checked node. Arbitrary reorderings and zero tokens are harmless.
The checked history D covers the visible signatures U and all active tokens. -/
def Good (T U : List Nib) : Prop :=
  ∃ n A D, (norm T).Perm A ∧ A.length ≤ n ∧ T ⊆ D ∧ U ⊆ D ∧ cheap ⊆ D ∧ check n A D

theorem good {T U} (p : Reach T U) : Good T U := by
  induction p with
  | start => exact ⟨8, init, cheap, by decide, by decide, by decide, by decide, by decide, verified⟩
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
    ∃ D, U ⊆ uniq D ∧ cheap ⊆ uniq D ∧ valid D := by
  obtain ⟨n,A,D,_,_,_,ud,cd,k⟩ := good p
  refine ⟨D,fun _ h => mem_uniq.mpr (ud h),fun _ h => mem_uniq.mpr (cd h),?_⟩
  cases n with
  | zero => exact k
  | succ n =>
    rw [check, Bool.and_eq_true] at k
    exact k.1

theorem cap (p : Reach T U) : ∀ W : List Nib, W.Nodup → W ⊆ U →
    (∀ x ∈ W, x ∉ [0,1,2,4,8]) → W.length ≤ 5 := by
  intro W nd wu outside
  obtain ⟨D,ud,cd,k⟩ := seen p
  have full : (W ++ cheap).Nodup := by
    refine List.nodup_append.mpr ⟨nd,by decide,?_⟩
    rintro x hx _ hy rfl
    exact outside x hx hy
  have sub : W ++ cheap ⊆ uniq D := List.append_subset.mpr ⟨fun _ m => ud (wu m),cd⟩
  have l := subLen full (fun _ m => sub m)
  rw [List.length_append, show cheap.length = 5 by decide] at l
  have h : (uniq D).length ≤ 10 := of_decide_eq_true (Bool.and_eq_true_iff.mp k).1
  omega

theorem resultStrong (p : Reach T U) (h : r ∈ U)
    (m : ∀ i ∈ [9,3,6,12,14,13,11,7], i ∈ U ∨ i ^^^ r ∈ U) :
    (r = 5 ∨ r = 10 ∨ r = 15) ∧
    (∀ x ∈ U, x = 5 ∨ x = 10 ∨ x = 15 → x = r) := by
  obtain ⟨D,ud,_,k⟩ := seen p
  have hd : need.all (fun i => (uniq D).contains i || (uniq D).contains (i ^^^ r)) := by
    rw [List.all_eq_true]
    exact fun i hi => Bool.or_eq_true_iff.mpr
      ((m i hi).imp (fun u => List.contains_iff_mem.mpr (ud u))
        (fun u => List.contains_iff_mem.mpr (ud u)))
  unfold valid at k
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).2 r (ud h)
  rw [hd] at hr
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true] at hr
  refine ⟨or_assoc.mp hr.1, fun x hx e => ?_⟩
  exact (hr.2 x (ud hx)).resolve_left (by grind)

theorem result (p : Reach T U) (h : r ∈ U)
    (m : ∀ i ∈ [9,3,6,12,14,13,11,7], i ∈ U ∨ i ^^^ r ∈ U) :
    r = 5 ∨ r = 10 ∨ r = 15 := (resultStrong p h m).1

end MC.Cut.Strip.Fold.Triad.Exterior.Palette
