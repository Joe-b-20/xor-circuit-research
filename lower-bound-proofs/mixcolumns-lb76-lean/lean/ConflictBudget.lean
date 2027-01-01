import AxisRigid
import FourPure

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh (highOnly)
open MC.Side (Val)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

private theorem differenceCover {α β : Type} [DecidableEq β]
    (V : List α) (k : α → β) (z : α → Nib) :
    ∃ D : List Nib,
      4 * D.length ≤ (V.length - (MC.Bipolar.distinctKeys k V).length + 1) *
        (V.length - (MC.Bipolar.distinctKeys k V).length + 1) ∧
      ∀ x ∈ V, ∀ y ∈ V, k x = k y → parity (z x ^^^ z y) → z x ^^^ z y ∈ D := by
  let f := fun x => parity (z x)
  refine ⟨(MC.Bipolar.pairs f k V).map (fun p => z p.1 ^^^ z p.2),?_,?_⟩
  · rw [List.length_map,← Nat.pow_two]
    exact MC.Bipolar.bound f k V
  intro x mx y my eq h
  have d : f x ≠ f y := by unfold f parity;unfold parity at h;bv_decide
  rcases MC.Bipolar.cover f k mx my eq d with m|m
  · exact List.mem_map.mpr ⟨_,m,rfl⟩
  exact List.mem_map.mpr ⟨_,m,BitVec.xor_comm ..⟩

/-- With at most two helpers on a pure axis the maximum number of
    opposite-parity pairs equals the number of helpers. -/
private theorem twoPureCover (B : List Val) (b : B.length ≤ 2) :
    ∃ D : List Nib, D.length ≤ B.length ∧
      ∀ x ∈ twelve ++ B, ∀ y ∈ twelve ++ B,
        x.extractLsb' 0 4 = y.extractLsb' 0 4 →
        parity (x.extractLsb' 4 4 ^^^ y.extractLsb' 4 4) →
        x.extractLsb' 4 4 ^^^ y.extractLsb' 4 4 ∈ D := by
  let k := fun x : Val => x.extractLsb' 0 4
  obtain ⟨D,h,t⟩ := differenceCover (twelve ++ B) k (fun x => x.extractLsb' 4 4)
  have u : (twelve.map k).length ≤ (MC.Bipolar.distinctKeys k (twelve ++ B)).length := by
    apply subLen (by unfold k; native_decide)
    intro c m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact MC.Bipolar.mem k (List.mem_append_left _ mx)
  rw [List.length_map] at u
  rw [List.length_append] at h
  have e := Nat.mul_le_mul
    (show twelve.length + B.length - (MC.Bipolar.distinctKeys k (twelve ++ B)).length + 1 ≤
      B.length + 1 by omega)
    (show twelve.length + B.length - (MC.Bipolar.distinctKeys k (twelve ++ B)).length + 1 ≤
      B.length + 1 by omega)
  refine ⟨D,?_,t⟩
  have lim := Nat.le_trans h e
  have z : B.length = 0 ∨ B.length = 1 ∨ B.length = 2 := by omega
  rcases z with z|z|z <;> rw [z] at lim ⊢ <;> omega

private theorem sameLows {x y : Mask} (s : Triple.Pair i j) (r : Conflict F x y) :
    nib i x = nib i y ∧ nib j x = nib j y := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨r.zero,r.three⟩
  exact ⟨r.three,r.zero⟩

private theorem sideDifferences (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g)
    (a : (P F i j).length ≤ 4) :
    ∃ D : List Nib, D.length ≤ (if (P F i j).length ≤ 2 then (P F i j).length else 0) ∧
    ∀ x y, Conflict F x y → nib j x = 0 → nib 7 x ^^^ nib 7 y ∈ D := by
  by_cases b : (P F i j).length ≤ 2
  · obtain ⟨D,u,t⟩ := twoPureCover (P F i j) b
    refine ⟨D,by rwa [if_pos b],?_⟩
    intro x y r v
    have z : nib i x ≠ 0 := by
      have actx := r.ax
      unfold act stripe at actx
      unfold nib at v ⊢
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    obtain ⟨e,f⟩ := sameLows s r
    have step := t _ (sideCovers p s r.left z v)
      _ (sideCovers p s r.right (by rwa [←e]) (by rwa [←f]))
    have eq (x : Mask) : (face i x).extractLsb' 0 4 = nib i x ∧
        (face i x).extractLsb' 4 4 = nib 7 x := by unfold face;bv_decide
    rw [(eq x).1,(eq y).1,(eq x).2,(eq y).2] at step
    exact step e r.different
  exact ⟨[],by simp,fun _ _ r v => (rigidAxis p s c d l h fixed (by omega) a r v).elim⟩

private theorem mixedDifferences (p : Valid F) (s : Triple.Pair i j) :
    let m := (M F i j).length
    let u := (MC.Bipolar.distinctKeys (fun g => (nib i (val g),nib j (val g))) (M F i j)).length
    ∃ D : List Nib, 4*D.length ≤ (m-u+1)*(m-u+1) ∧
    ∀ x y, Conflict F x y → nib i x ≠ 0 → nib j x ≠ 0 → nib 7 x ^^^ nib 7 y ∈ D := by
  obtain ⟨D,u,t⟩ := differenceCover (M F i j)
    (fun g => (nib i (val g),nib j (val g))) (fun g => nib 7 (val g))
  refine ⟨D,u,?_⟩
  intro x y r v w
  obtain ⟨e,f⟩ := sameLows s r
  obtain ⟨g,mg,a,gx,gy⟩ := fullMixed p s r.left v w
  obtain ⟨k,mk,b,kx,ky⟩ := fullMixed p s r.right (by rwa [←e]) (by rwa [←f])
  have q := t g mg k mk (Prod.ext (gx.trans (e.trans kx.symm)) (gy.trans (f.trans ky.symm)))
  have ax : nib 7 (val g) = nib 7 x := by unfold face at a;bv_decide
  have by' : nib 7 (val k) = nib 7 y := by unfold face at b;bv_decide
  rw [ax,by'] at q
  exact q r.different

/-- The eight required odd differences split among the two pure axes
    and the mixed labels. A rigid axis contributes none. -/
theorem conflictBudget (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g)
    (a : (P F i j).length ≤ 4) (b : (P F j i).length ≤ 4) :
    let m := (M F i j).length
    let u := (MC.Bipolar.distinctKeys (fun g => (nib i (val g),nib j (val g))) (M F i j)).length
    32 ≤ (m-u+1)*(m-u+1) +
      4*(if (P F i j).length ≤ 2 then (P F i j).length else 0) +
      4*(if (P F j i).length ≤ 2 then (P F j i).length else 0) := by
  have t : Triple.Pair j i := s.symm.imp And.symm And.symm
  obtain ⟨A,u,r⟩ := sideDifferences p s c d l h fixed a
  obtain ⟨B,v,q⟩ := sideDifferences p t c d l h fixed b
  obtain ⟨C,w,z⟩ := mixedDifferences p s
  let U : List Nib := [1,2,4,7,8,11,13,14]
  have tab : U.all parity := by unfold U; native_decide
  have e : U.length ≤ (A ++ B ++ C).length := by
    apply subLen (by unfold U; native_decide)
    intro o mo
    obtain ⟨x,y,k,rfl⟩ := Exterior.oddConflicts33 p.ok (by omega) (List.all_eq_true.mp tab _ mo)
    by_cases i0 : nib i x = 0
    · exact List.mem_append_left _ (List.mem_append_right _ (q _ _ k i0))
    by_cases j0 : nib j x = 0
    · exact List.mem_append_left _ (List.mem_append_left _ (r _ _ k j0))
    exact List.mem_append_right _ (z _ _ k i0 j0)
  rw [List.length_append,List.length_append] at e
  change 8 ≤ _ at e
  dsimp only
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
