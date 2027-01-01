import Bipolar
import CutRates
import Contact

namespace MC.Bipolar
open MC.Cut
set_option maxHeartbeats 1000000

def lowTargets : List Nib := [3,6,12,9,14,13,11,7]

variable {α : Type}

/-- Each target has either a direct low label or a pair of parent values
with equal foreign labels. -/
def scored (f g : α → Nib) (U : List α) (t : Nib) :=
    (∃ v ∈ U, f v = t) ∨ ∃ v ∈ U, ∃ w ∈ U, g v = g w ∧ f v ^^^ f w = t

theorem scoredBound (f g : α → Nib) {U : List α} {T : List Nib}
    (d : T.Nodup) (z : (0 : Nib) ∉ T) (s : ∀ t ∈ T, scored f g U t) :
    2 * T.length ≤ 2 * (distinctKeys f U).length +
      (U.length - (distinctKeys g U).length + 1) *
      (U.length - (distinctKeys g U).length) := by
  let tag (p : α × α) := f p.1 ^^^ f p.2
  have m : T ⊆ distinctKeys f U ++ (allPairs g U).map tag := by
    intro t a
    rcases s t a with ⟨v,h,rfl⟩ | ⟨v,h,w,k,c,e⟩
    · exact List.mem_append.mpr (.inl (mem f h))
    apply List.mem_append.mpr
    right
    have n : v ≠ w := by
      rintro rfl
      rw [BitVec.xor_self] at e
      have u : t = (0 : Nib) := e.symm
      exact z (u ▸ a)
    rcases allCover g h k c n with p | p
    · exact List.mem_map.mpr ⟨_,p,e⟩
    exact List.mem_map.mpr ⟨_,p,(BitVec.xor_comm _ _).trans e⟩
  have h := MC.Reverse.subLen d (ys:=distinctKeys f U ++ (allPairs g U).map tag) (fun _ a => m a)
  rw [List.length_append,List.length_map] at h
  have p := allBound g U
  omega

private def canScore (K : List Nib) (t : Nib) :=
  K.contains t || K.any fun x => K.any fun y => x ^^^ y == t

private theorem capThree : ∀ x y z : Nib,
    (lowTargets.filter (canScore [x,y,z])).length ≤ 5 := by native_decide

private theorem pad {L : List Nib} (l : L.length ≤ 3) :
    ∃ x y z, L ⊆ [x,y,z] := by
  match L with
  | [] => exact ⟨0,0,0,by simp⟩
  | [x] => exact ⟨x,0,0,by simp⟩
  | [x,y] => exact ⟨x,y,0,by simp⟩
  | [x,y,z] => exact ⟨x,y,z,List.Subset.refl _⟩
  | _::_::_::_::_ => simp at l

theorem scoredFour (f g : α → Nib) {U : List α} {T : List Nib} (d : T.Nodup)
    (z : T ⊆ lowTargets) (n : 6 ≤ T.length) (s : ∀ t ∈ T, scored f g U t) :
    4 ≤ (distinctKeys f U).length := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨x,y,z',k⟩ := pad (L:=distinctKeys f U) (by omega)
  have u : T ⊆ lowTargets.filter (canScore [x,y,z']) := by
    intro t a
    apply List.mem_filter.mpr
    refine ⟨z a,?_⟩
    rw [canScore,Bool.or_eq_true]
    rcases s t a with ⟨v,m,rfl⟩ | ⟨v,m,w,q,_,e⟩
    · exact .inl (List.contains_iff_mem.mpr (k (mem f m)))
    exact .inr (List.any_eq_true.mpr ⟨_,k (mem f m),List.any_eq_true.mpr
      ⟨_,k (mem f q),beq_iff_eq.mpr e⟩⟩)
  have p := MC.Reverse.subLen d (ys:=lowTargets.filter (canScore [x,y,z'])) (fun _ a => u a)
  have := capThree x y z'
  omega

private theorem improve {a b n : Nat} (l : n ≤ 6) (r : 4 ≤ b)
    (p : 2 * 8 ≤ 2*a + (n-b+1)*(n-b)) : 5 ≤ a := by
  have t : (n-b+1)*(n-b) ≤ 3*2 := Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem tooFew {a b n : Nat} (l : n ≤ 6) (r : 5 ≤ b) (k : a ≤ 6)
    (p : 2 * 8 ≤ 2*a + (n-b+1)*(n-b)) : False := by
  have t : (n-b+1)*(n-b) ≤ 2*1 := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem rookGeneral (f g : α → Nib) {U : List α} (l : U.length ≤ 6)
    (a : ∀ t ∈ lowTargets, scored f g U t) (b : ∀ t ∈ lowTargets, scored g f U t) : False := by
  have z : (0 : Nib) ∉ lowTargets := by decide
  have d : lowTargets.Nodup := by decide
  have m := scoredFour g f d (List.Subset.refl _) (by decide) b
  have k := improve l m (scoredBound f g d z a)
  exact tooFew l k (Nat.le_trans (length g U) l) (scoredBound g f d z b)

theorem rookBound {U : List (Nib × Nib)} (l : U.length ≤ 6)
    (a : ∀ t ∈ lowTargets, (∃ v ∈ U, v.1 = t) ∨
      ∃ v ∈ U, ∃ w ∈ U, v.2 = w.2 ∧ v.1 ^^^ w.1 = t)
    (b : ∀ t ∈ lowTargets, (∃ v ∈ U, v.2 = t) ∨
      ∃ v ∈ U, ∃ w ∈ U, v.1 = w.1 ∧ v.2 ^^^ w.2 = t) : False :=
  rookGeneral Prod.fst Prod.snd l a b
end MC.Bipolar
