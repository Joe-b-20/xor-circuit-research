import RouteResult
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 3400000
set_option maxRecDepth 8800

/-- A five-gate replacement for two uses of the same high input pair.
The indices are zero-based in execution order. -/
def growth : List Gate :=
  let gs := witness.reverse
  let a : Mask := 0x10100000
  let b : Mask := 0x08000000
  let z := a ^^^ b
  let v := z ^^^ 0x80000000
  let w := v ^^^ 0x00800000
  let patch : List Gate := [(a,b),(z,0x80000000),(v,0x00800000),(w,b),(w,a)]
  (gs.take 31 ++ patch ++ (gs.drop 32).take 8 ++ gs.drop 41).reverse

theorem freshWires {F : List Gate} (v : (wires F).Nodup) : Fresh F := by
  induction F with
  | nil => exact True.intro
  | cons g F ih =>
    rw [wires_cons,List.nodup_cons] at v
    exact ⟨v.1,ih v.2⟩

theorem increases :
    Computes growth ∧ Fresh growth ∧ growth.length = 91 ∧
    copies growth = 2 ∧ blanks growth = 1 ∧ (rebuild growth outputs).length = 92 := by
  have a : wellFormed growth ∧ outputs.all (wires growth).contains ∧
      (wires growth).Nodup ∧ growth.length = 91 ∧ copies growth = 2 ∧
      blanks growth = 1 ∧ (rebuild growth outputs).length = 92 := by native_decide
  exact ⟨⟨a.1,fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp a.2.1 _ h)⟩,
    freshWires a.2.2.1,a.2.2.2⟩

theorem notNonincreasing :
    ¬∀ F, Computes F → Fresh F → (rebuild F outputs).length ≤ F.length := by
  intro t
  obtain ⟨a,b,c,_,_,d⟩ := increases
  have := t growth a b;omega

#print axioms MC.Cut.Strip.Zones.increases
#print axioms MC.Cut.Strip.Zones.notNonincreasing
end MC.Cut.Strip.Zones
