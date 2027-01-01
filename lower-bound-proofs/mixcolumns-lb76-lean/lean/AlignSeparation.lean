import AlignExchange
import MixedValid
import MixedFresh
import MarkCover
import MarkedPair
import TriangleFive
import UnitTwelve

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Side.Optimal
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F L K : List Gate} {g h a : Gate} {i j : Nat} {f : Nib → Nib}
variable {H : List MC.Side.Val}

theorem viewedLow (i j : Nat) (f : Nib → Nib) (x : Mask) :
    low (tuned j i f x) = nib j x := by
  unfold MC.Side.Optimal.low tuned
  bv_decide

/-- Exchange one basis element for any transfer that uses that coordinate.
    The two projected families cannot include a triangle joining two such
    transfer labels. A marked triangle would require exactly such a pair. -/
theorem markedZero (p : Valid F) (s : Triple.Pair i j)
    (v : View F i j L K f H) (sub : L ⊆ transfers F j)
    (ind : (nibSums (L.map (signal i j))).Nodup) (nd : L.Nodup)
    (cap : (activeList F j).length ≤ 13 + L.length)
    (cover : (transfers F j).map (signal i j) ⊆ nibSums (L.map (signal i j)))
    {b : Nib} (mb : b ∈ L.map (signal i j)) :
    ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      nibChi (L.map (signal i j)) b (nib i (val g)) = false ∧
      nibChi (L.map (signal i j)) b (nib i g.1) = false ∧
      nibChi (L.map (signal i j)) b (nib i g.2) = false := by
  apply markedPair p s v.lin.2 v.closed
  · intro g m _ u w
    rw [val,nibXor]
    exact nibChiAdd mb (coversAll p s cover (Flow.parents p m).1 u)
      (coversAll p s cover (Flow.parents p m).2 w)
  · apply markCover p s cover mb v.opt v.closed
    · intro g m u w y h n r t e
      obtain ⟨kg,fg⟩ := v.freshTriangle p s m u w y
      obtain ⟨kh,fh⟩ := v.freshTriangle p s n r t (e ▸ y)
      exact mapUnique v.nd kh kg (fresh_unique v.opt fh fg (by rw [viewedLow,viewedLow,e]))
    · intro g m u w y
      have k := fresh_nonunit v.opt (v.freshTriangle p s m u w y).2
      rwa [viewedLow] at k
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mb
  exact v.apart p s sub ind nd cap ma

/-- The independent coordinates separate every possible mixed low value. -/
theorem tightTriangles (p : Valid F) (s : Triple.Pair i j)
    (size : (F.filter Triple.live).length ≤ 26) (pos : 1 ≤ (P F i j).length) :
    ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      nib i (val g) = 0 ∧ nib i g.1 = 0 ∧ nib i g.2 = 0 := by
  obtain ⟨L,sub,ind,nd,cover,cap⟩ := activeBasis p s size pos
  obtain ⟨K,f,H,v⟩ := viewOf p s sub ind nd cap
  intro g m z u w
  have sep {x : Mask} (r : x ∈ wires F) (d : nib j x ≠ 0)
      (all : ∀ b ∈ L.map (signal i j), nibChi (L.map (signal i j)) b (nib i x) = false) :
      nib i x = 0 := by
    apply Classical.byContradiction; intro n
    obtain ⟨b,mb,t⟩ := nibChiExists ind (coversAll p s cover r d) n
    rw [all b mb] at t
    contradiction
  have marks (b : Nib) (mb : b ∈ L.map (signal i j)) :=
    markedZero p s v sub ind nd cap cover mb g m z u w
  exact ⟨sep (tailVal (List.mem_map_of_mem m)) z (fun b r => (marks b r).1),
    sep (Flow.parents p m).1 u (fun b r => (marks b r).2.1),
    sep (Flow.parents p m).2 w (fun b r => (marks b r).2.2)⟩

/-- Equality in the joint 26-live lower bound precludes every mixed helper. -/
theorem tenSeparated (p : Valid F) (n : (F.filter Triple.live).length ≤ 26) :
    (M F 0 3).length = 0 := by
  apply Classical.byContradiction; intro d
  have m : 1 ≤ (M F 0 3).length := by omega
  have := Triple.sixteen p
  have := Triple.extraCost F
  by_cases a : (P F 0 3).length = 0
  · by_cases b : (P F 3 0).length = 0
    · have := Shear.allMixedTwelve p a b
      omega
    have s : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
    have := triangleEleven p s m (tightTriangles p s n (by omega))
    omega
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have := triangleEleven p s m (tightTriangles p s n (by omega))
  omega

#print axioms tenSeparated
end
end MC.Cut.Strip.Fold.Triad.TwoGap
