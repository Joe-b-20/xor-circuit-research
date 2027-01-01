import ReplayTips
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical

/-- Simultaneous full and partial views in the same block have at most
four output slots. This check concerns the fixed AES windows only. -/
theorem sameWindow (a : i ∈ positions) (b : j ∈ positions) (e : block i = block j)
    (u : awayAt i t) (v : ¬awayAt j t) (n : t < 32) :
    Echo.capacityAt (block i) t ≤ 4 := by
  have table : ∀ i ∈ positions, ∀ j ∈ positions, ∀ t ∈ List.range 32,
      block i = block j → (Lens.window i).getLsbD t = false →
      (Lens.window j).getLsbD t = true → Echo.capacityAt (block i) t ≤ 4 := by native_decide
  exact table i a j b t (List.mem_range.mpr n) e u (by simpa [awayAt] using v)

theorem allPure (q : Exact F T r) (d : 4 < repeats F) :
    ∀ x ∈ limits F T, singleLane x := by
  intro x m
  obtain ⟨g,v,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,e⟩ := sharedMem.mp (List.mem_filter.mp v).1
  obtain ⟨i,j,o⟩ := orient q a e
  have s := (List.mem_filter.mp o.2.2.1).1
  have u := (List.mem_filter.mp o.2.2.2.1).1
  have ne : block i ≠ block j := by
    intro l
    obtain ⟨t,w⟩ := bitOf q.nz
    have y := o.outside w
    have z := sameWindow s u l y.2.2.1 (Trail.visible (Echo.seesKey q o) w)
      (BitVec.lt_of_getLsbD w)
    have c : block i = r := regionMark q y
    rw [c] at z
    have := Echo.repeatBound q w
    omega
  have eq : val g ^^^ T = seeAt i (val g) := by
    rw [←o.2.2.2.2.2.1,Flow.rest];bv_decide
  rw [eq];exact Flow.overlap s u ne o.2.2.2.2.2.2

theorem byTips (q : Exact F T r) (d : 4 < repeats F) :
    88 + Routes.absent F ≤ F.length + 3 * (tips F).length := by
  obtain ⟨H,w,f,v,c,l⟩ := makeRoot q.valid (allPure q d)
  rw [limits,List.length_map] at l
  exact tipPrice q w f v c l

theorem repeatLimit (p : Valid F) (v : routedCost F ≤ 90) :
    repeats F ≤ 8 := by
  by_cases d : 4 < repeats F
  · obtain ⟨T,r,_,h,_,k,q,_,l⟩ := forest p v (by omega)
    have a := atMostTwo q l
    rw [limits,List.length_map] at a
    have := byTips q d
    have := Routes.balance F
    omega
  omega

theorem floor82 (p : Valid F) (v : routedCost F ≤ 90) :
    82 + Routes.absent F ≤ F.length := by
  have a := repeatLimit p v
  have y := Routes.balance F
  by_cases r : 0 < repeats F
  · have := Lens.ninety p r;omega
  have := Routes.route88 p
  omega

end
end MC.Cut.Strip.Replay
