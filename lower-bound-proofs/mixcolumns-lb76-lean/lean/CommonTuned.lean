import CommonClosure
import MixedCatalog

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes MC.Side.Optimal
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {F : List Gate} {i j : Nat} {f f' : Nib → Nib} {H K : List MC.Side.Val}

private theorem lowTuned (j i : Nat) (f : Nib → Nib) (x : Mask) :
    MC.Side.Optimal.low (Triple.tuned j i f x) = nib j x := by
  unfold MC.Side.Optimal.low Triple.tuned
  bv_decide

theorem tunedTri (p : Valid F) (l : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (h : ClosedOn F i j f H) (g : Gate) (m : g ∈ F)
    (z : nib j (val g) ≠ 0) (a : nib j g.1 ≠ 0) (b : nib j g.2 ≠ 0) :
    Tri H (nib j g.1) (nib j g.2) (nib j (val g)) := by
  have eq : Triple.tuned j i f (val g) =
      Triple.tuned j i f g.1 ^^^ Triple.tuned j i f g.2 := by
    unfold Triple.tuned val
    rw [nibXor,nibXor,nibXor,l,BitVec.xor_append]
    bv_decide
  have w : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
  obtain ⟨u,v⟩ := Flow.parents p m
  refine ⟨_,h _ u,_,h _ v,?_,lowTuned _ _ _ _,lowTuned _ _ _ _,?_,a,b,z⟩
  · rw [←eq]; exact h _ w
  rw [←eq,lowTuned]

/-- Two tunings of one program share the same nonzero low triangles,
even if they give distinct high nibbles on every intermediate wire. -/
theorem commonTuned (p : Valid F) (s : Triple.Pair i j)
    (l : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (r : ∀ x y, f' (x ^^^ y) = f' x ^^^ f' y)
    (h : ClosedOn F i j f H) (k : ClosedOn F i j f' K) :
    ∀ t ∈ MC.Side.targets, Common H K (MC.Side.Optimal.low t) := by
  have cert := triangleClosure p s (P := Common H K) (fun _ m => .unit m)
    (fun g mg z a b u v => .step u v (tunedTri p l h g mg z a b) (tunedTri p r k g mg z a b))
  intro t mt
  have tab : ∀ y ∈ MC.Side.targets, MC.Side.Optimal.low y ∈
      ([3,6,12,9,14,13,11,7] : List Nib) := by native_decide
  exact cert _ (tab _ mt)

end MC.Cut.Strip.Fold.Triad.TwoGap
