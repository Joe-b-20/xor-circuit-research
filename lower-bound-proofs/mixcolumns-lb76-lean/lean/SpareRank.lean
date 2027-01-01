import SpillPair
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b c : Gate}

/-- A dependent generator may be dropped without changing the span. -/
theorem omitExterior {L : List Gate} (d : ext M g ∈ sums ((L.filter fun k => k != g).map (ext M))) :
    sums (L.map (ext M)) ⊆ sums ((L.filter fun k => k != g).map (ext M)) := by
  apply Innovations.included
  intro x i
  obtain ⟨h,m,rfl⟩ := List.mem_map.mp i
  by_cases e : h = g
  · subst h;exact d
  exact MC.Reverse.memberSum (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [e]⟩))

/-- With at most one extra carrier, deleting a dependent carrier leaves
a family in which no further generator may be dropped. -/
theorem spareRank (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length+1)
    (mg : g ∈ carriers F B M) (ma : a ∈ carriers F B M) (ga : g ≠ a)
    (dep : ext M a ∈ sums ((((carriers F B M).filter fun k => k != g).filter
      fun k => k != a).map (ext M))) : ext M g ∉ sums (otherParts F B M g) := by
  intro h
  let L := (carriers F B M).filter fun k => k != g
  have q : sums ((carriers F B M).map (ext M)) ⊆ sums (L.map (ext M)) :=
    omitExterior (g:=g) h
  have t := subLen nd (Innovations.included ((s.trans q).trans (omitExterior dep)))
  rw [Innovations.sumsize, Innovations.sumsize,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2), List.length_map] at t
  have d : L.length < (carriers F B M).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨g,mg,by simp⟩
  have u : (L.filter fun k => k != a).length < L.length :=
    List.length_filter_lt_length_iff_exists.mpr
      ⟨a,List.mem_filter.mpr ⟨ma,by simp [Ne.symm ga]⟩,by simp⟩
  omega

theorem pairSpare (p : Valid F) (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length+1) (ma : a ∈ carriers F B M)
    (mb : b ∈ carriers F B M) (ne : a ≠ b) (eq : ext M a = ext M b) :
    ∀ g ∈ carriers F B M, g ≠ a → g ≠ b → ext M g ∉ sums (otherParts F B M g) := by
  have _ := p.fr
  intro g mg ga gb
  apply spareRank nd s cap mg ma ga
  rw [eq]
  exact MC.Reverse.memberSum (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mb,by simp [Ne.symm gb]⟩,by simp [Ne.symm ne]⟩))

theorem tripleSpare (p : Valid F) (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length+1) (ma : a ∈ carriers F B M)
    (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M) (ne : [a,b,c].Nodup)
    (eq : ext M a ^^^ ext M b = ext M c) :
    ∀ g ∈ carriers F B M, g ≠ a → g ≠ b → g ≠ c → ext M g ∉ sums (otherParts F B M g) := by
  have _ := p.fr
  intro g mg ga gb gc
  apply spareRank nd s cap mg mc gc
  simp at ne
  rw [← eq]
  apply Innovations.add
  · exact MC.Reverse.memberSum (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨ma,by simp [Ne.symm ga]⟩,by simp [ne.1.2]⟩))
  exact MC.Reverse.memberSum (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mb,by simp [Ne.symm gb]⟩,by simp [ne.2]⟩))


theorem twoSpare (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length+1)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M) (ne : a ≠ b)
    (ha : ext M a ∈ sums (((carriers F B M).filter (fun g => g != a && g != b)).map (ext M)))
    (hb : ext M b ∈ sums (((carriers F B M).filter (fun g => g != a && g != b)).map (ext M))) :
    False := by
  apply spareRank nd s cap ma mb ne
  · rw [List.filter_filter]
    simpa only [Bool.and_comm] using hb
  refine Innovations.included ?_ ha
  intro x i
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp i
  obtain ⟨v,d⟩ := List.mem_filter.mp m
  exact MC.Reverse.memberSum (List.mem_map_of_mem (List.mem_filter.mpr ⟨v,(Bool.and_eq_true_iff.mp d).1⟩))

#print axioms pairSpare
#print axioms tripleSpare
#print axioms twoSpare
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
