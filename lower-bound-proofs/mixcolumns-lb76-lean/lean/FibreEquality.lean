import Octet33
import Bipolar

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd move Conflict)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y z w e : Mask} {u : Nib}

open TwoGap (lowKey)
namespace FibreEquality

private theorem splitCount {α : Type} (L : List α) (f : α → Bool) :
    (L.filter f).length + (L.filter fun x => !f x).length = L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases hx : f x <;> simp [hx] <;> omega

private def shifts (A B : Word) : List Nib :=
  A.flatMap fun a => B.map fun b => nib 7 a ^^^ nib 7 b

private theorem shiftsSize (A B : Word) : (shifts A B).length = A.length * B.length := by
  induction A with
  | nil => simp [shifts]
  | cons a A ih =>
    unfold shifts at ih ⊢
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]

private theorem smallProduct {a b : Nat} (h : 0 < a+b) (k : a+b ≤ 5) :
    2 * (a*b) + 3 ≤ 3 * (a+b) := by
  have d : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- In a low class of size at most five, twice the number of
    opposite-parity pairs is at most three times the duplicate count. -/
private theorem fibreCount (n : Nat) (V : Word) (len : V.length ≤ n)
    (small : ∀ c : Nib × Nib, (V.filter fun x => lowKey x == c).length ≤ 5) :
    ∃ (L : List (Nib × Nib)) (D : List Nib),
      (∀ x ∈ V, lowKey x ∈ L) ∧
      (∀ x ∈ V, ∀ y ∈ V, lowKey x = lowKey y → odd x → odd y = false →
        nib 7 x ^^^ nib 7 y ∈ D) ∧
      2*D.length + 3*L.length ≤ 3*V.length := by
  induction n generalizing V with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : V.length = 0)]
    exact ⟨[],[],by simp⟩
  | succ n ih =>
    cases V with
    | nil => exact ⟨[],[],by simp⟩
    | cons z T =>
      let V := z :: T
      let c := fun t => lowKey t == lowKey z
      let H := V.filter c
      let R := V.filter fun y => !c y
      let A := H.filter odd
      let B := H.filter fun y => !odd y
      have t : H.length + R.length = V.length := splitCount V c
      have q : A.length + B.length = H.length := splitCount H odd
      have p : 0 < H.length := List.length_pos_of_mem (a:=z) (by simp [H,V,c])
      change V.length ≤ n+1 at len
      have u : H.length ≤ 5 := small (lowKey z)
      have r : R.Sublist V := List.filter_sublist
      obtain ⟨L,D,a,b,d⟩ := ih R (by omega) (fun w =>
        Nat.le_trans (r.filter _).length_le (small w))
      refine ⟨lowKey z::L,shifts A B ++ D,?_,?_,?_⟩
      · intro x m
        by_cases k : lowKey x = lowKey z
        · exact List.mem_cons.mpr (.inl k)
        exact List.mem_cons.mpr (.inr (a x (List.mem_filter.mpr ⟨m,by simp [c,k]⟩)))
      · intro x m y j eq ox oy
        by_cases k : lowKey y = lowKey z
        · have ma : x ∈ A := List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨m,by simp [c,eq,k]⟩,ox⟩
          have mb : y ∈ B := List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨j,by simp [c,k]⟩,by simp [oy]⟩
          exact List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨_,ma,List.mem_map.mpr ⟨_,mb,rfl⟩⟩)
        exact List.mem_append_right _ (b x (List.mem_filter.mpr ⟨m,by simp [c,eq,k]⟩)
          y (List.mem_filter.mpr ⟨j,by simp [c,k]⟩) eq ox oy)
      change _ ≤ 3*V.length
      rw [List.length_append,List.length_cons,shiftsSize]
      have := smallProduct (a:=A.length) (b:=B.length) (by omega) (by omega)
      omega

end FibreEquality

open FibreEquality in
/-- Five repeated labels can realize all eight odd differences only
    if there is a single class containing at least six keys. -/
theorem fibreSixAt {V : Word} (a : ∀ u : Nib, TwoGap.Shear.parity u →
    ∃ x ∈ V, ∃ y ∈ V, lowKey x = lowKey y ∧ odd x ∧ odd y = false ∧
      nib 7 x ^^^ nib 7 y = u)
    (bill : V.length ≤ (MC.Bipolar.distinctKeys lowKey V).length + 5) :
    ∃ c : Nib × Nib, 6 ≤ (V.filter fun x => lowKey x == c).length := by
  apply Classical.byContradiction
  intro h
  obtain ⟨L,D,f,d,b⟩ := fibreCount V.length V (Nat.le_refl _) (fun c =>
    Nat.le_of_not_gt (fun q => h ⟨c,q⟩))
  have k : (MC.Bipolar.distinctKeys lowKey V).length ≤ L.length := by
    apply subLen (MC.Bipolar.nodup _ _)
    intro c m
    obtain ⟨x,q,rfl⟩ := (MC.Bipolar.spec lowKey V _).mp m
    exact f _ q
  let U : List Nib := [1,2,4,7,8,11,13,14]
  have tab : U.all TwoGap.Shear.parity := by unfold U; native_decide
  have e : U.length ≤ D.length := by
    apply subLen (by unfold U; native_decide)
    intro u m
    obtain ⟨x,mx,y,my,eq,ox,oy,rfl⟩ := a _ (List.all_eq_true.mp tab _ m)
    exact d x mx y my eq ox oy
  change 8 ≤ D.length at e
  omega

/-- The single-axis specialization for twelve anchors and at most five helpers. -/
theorem fibreSix {V : Word} (_vd : V.Nodup) (a : ∀ u : Nib, TwoGap.Shear.parity u →
    ∃ x ∈ V, ∃ y ∈ V, lowKey x = lowKey y ∧ odd x ∧ odd y = false ∧
      nib 7 x ^^^ nib 7 y = u)
    (n : V.length ≤ 17) (l : 12 ≤ (MC.Bipolar.distinctKeys lowKey V).length) :
    ∃ c : Nib × Nib, 6 ≤ (V.filter fun x => lowKey x == c).length := by
  exact fibreSixAt a (by omega)

/-- The anchors have different low labels. If five additional keys suffice
    to realize all eight odd differences, all five repeat one anchor label. -/
theorem fibreMono {A B : Word} (d : (A.map lowKey).Nodup) (b : B.length ≤ 5)
    (a : ∀ u : Nib, TwoGap.Shear.parity u →
      ∃ x ∈ A ++ B, ∃ y ∈ A ++ B, lowKey x = lowKey y ∧ odd x ∧ odd y = false ∧
        nib 7 x ^^^ nib 7 y = u) :
    ∃ c : Nib × Nib, c ∈ A.map lowKey ∧ ∀ y ∈ B, lowKey y = c := by
  have k : (A.map lowKey).length ≤ (MC.Bipolar.distinctKeys lowKey (A ++ B)).length := by
    apply subLen d
    intro c m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact MC.Bipolar.mem lowKey (List.mem_append_left _ mx)
  rw [List.length_map] at k
  obtain ⟨c,r⟩ := fibreSixAt a (by rw [List.length_append]; omega)
  let f := fun x => lowKey x == c
  have u : ((A.filter f).map lowKey).length ≤ [c].length := by
    apply subLen (d.sublist (List.filter_sublist.map _))
    intro t m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact List.mem_singleton.mpr (eq_of_beq (List.mem_filter.mp mx).2)
  rw [List.length_map,List.length_singleton] at u
  change 6 ≤ ((A ++ B).filter f).length at r
  rw [List.filter_append,List.length_append] at r
  have := List.length_filter_le f B
  obtain ⟨x,mx⟩ := List.exists_mem_of_length_pos (by omega : 0 < (A.filter f).length)
  refine ⟨c,List.mem_map.mpr ⟨x,(List.mem_filter.mp mx).1,eq_of_beq (List.mem_filter.mp mx).2⟩,?_⟩
  intro y my
  exact eq_of_beq (List.length_filter_eq_length_iff.mp
    (by omega : (B.filter f).length = B.length) _ my)

end
end MC.Cut.Strip.Fold.Triad.Exterior
