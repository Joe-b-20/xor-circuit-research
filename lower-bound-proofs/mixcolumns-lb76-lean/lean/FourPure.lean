import LabelRank
import FibreEquality
import AxisSpread

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh (highOnly)
open MC.Side (Val)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

/-- Encode one axis in stripes 0 and 7 to use the same fibre count on either side. -/
def encodeSide (v : Val) : Mask :=
  let z := fun k => if v.getLsbD k then MC.unit (k % 4 * 8 + (if k < 4 then 0 else 7)) else 0
  z 0 ||| z 1 ||| z 2 ||| z 3 ||| z 4 ||| z 5 ||| z 6 ||| z 7

theorem encodeSpec : ∀ v : Val, lowKey (encodeSide v) = (v.extractLsb' 0 4,0) ∧
    nib 7 (encodeSide v) = v.extractLsb' 4 4 := by native_decide

def twelve : List Val := [1,2,4,8] ++ MC.Side.targets

theorem sideCovers (p : Valid F) (s : Triple.Pair i j) {x : Mask}
    (m : x ∈ wires F) (a : nib i x ≠ 0) (b : nib j x = 0) :
    face i x ∈ twelve ++ P F i j := by
  have t := pureSet p s m b
  apply List.mem_append.mpr
  rcases List.mem_append.mp t with u|u
  · have tab : ∀ v ∈ MC.Side.base ++ MC.Side.targets, v.extractLsb' 0 4 ≠ 0 →
        v ∈ twelve := by native_decide
    exact .inl (tab _ u (by unfold face; bv_decide))
  exact .inr u

theorem fiveAtOneLabel (p : Valid F) (s : Triple.Pair i j) (b : (P F i j).length ≤ 5)
    (all : ∀ u : Nib, parity u → ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = u ∧
      nib i x ≠ 0 ∧ nib j x = 0) :
    ∃ a ∈ Label.standard, ∀ x ∈ P F i j, x.extractLsb' 0 4 = a := by
  let A := twelve.map encodeSide
  let B := (P F i j).map encodeSide
  have d : (A.map lowKey).Nodup := by unfold A; native_decide
  have l : B.length ≤ 5 := by simpa only [B,List.length_map] using b
  have mem (x : Mask) (m : x ∈ wires F) (a : nib i x ≠ 0) (k : nib j x = 0) :
      encodeSide (face i x) ∈ A ++ B := by
    have := List.mem_map_of_mem (f:=encodeSide) (sideCovers p s m a k)
    rwa [List.map_append] at this
  have f := Exterior.fibreMono d l (by
    intro u hu
    obtain ⟨x,y,v,e,a,k⟩ := all u hu
    have eq : nib i x = nib i y ∧ nib j x = nib j y := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨v.zero,v.three⟩
      exact ⟨v.three,v.zero⟩
    have x0 := mem x v.left a k
    have y0 := mem y v.right (by rwa [←eq.1]) (by rwa [←eq.2])
    have lo : lowKey (encodeSide (face i x)) = lowKey (encodeSide (face i y)) := by
      rw [(encodeSpec _).1,(encodeSpec _).1]
      apply Prod.ext
      · change (face i x).extractLsb' 0 4 = (face i y).extractLsb' 0 4
        unfold face
        bv_decide
      rfl
    have hi : nib 7 (encodeSide (face i x)) ^^^ nib 7 (encodeSide (face i y)) = u := by
      rw [(encodeSpec _).2,(encodeSpec _).2]
      unfold face;bv_decide
    have op : (odd (encodeSide (face i x)) ∧ odd (encodeSide (face i y)) = false) ∨
        (odd (encodeSide (face i y)) ∧ odd (encodeSide (face i x)) = false) := by
      unfold odd parity
      unfold parity at hu
      bv_decide
    rcases op with ⟨r,t⟩|⟨r,t⟩
    · exact ⟨_,x0,_,y0,lo,r,t,hi⟩
    exact ⟨_,y0,_,x0,lo.symm,r,t,(BitVec.xor_comm ..).trans hi⟩)
  obtain ⟨c,m,h⟩ := f
  have tab : ∀ y ∈ A.map lowKey, y.1 ∈ Label.standard := by unfold A;native_decide
  refine ⟨c.1,tab _ m,?_⟩
  intro x mx
  have t := h _ (List.mem_map_of_mem (f:=encodeSide) mx)
  rw [(encodeSpec _).1] at t
  exact congrArg Prod.fst t

/-- In the compact equality case neither axis can spend five pure helpers. -/
theorem fourPure (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g) :
    (F.filter (own j)).length ≤ 4 := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨_,b,_⟩ := compactAxisBound p s c d l h fixed
  obtain ⟨a,ma,same⟩ := fiveAtOneLabel p s (by rwa [compactOwn p s fixed])
    (fiveConflicts p s c d l h fixed large)
  have rank := Label.oneFull p s ma same
  have q := oppositeAtRank p s 4 rank (by omega)
  have t : Triple.Pair j i := s.symm.imp And.symm And.symm
  rw [compactOwn p t fixed] at q
  have m := rank ((M F i j).map (fun g => nib i (val g))) (by
    intro x w nz
    by_cases z : nib i x = 0
    · rw [z]; exact nibZero _
    obtain ⟨g,r,_,e,_⟩ := fullMixed p s w z nz
    exact nibIncl (List.mem_map.mpr ⟨_,r,e⟩))
  rw [List.length_map] at m
  have := size F s
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
