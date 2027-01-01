import PortalsStage
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}

theorem nextInvisible (p : Valid F) (v : a.1 ∈ usesAt F a.2)
    (z : seeAt a.1 (val a.2) = 0) (s : Sends F t a d) (m : d ∈ arrivals F r) :
    seeAt d.1 (val d.2) = 0 := by
  have y := placedView (val a.2) (nonstage v) d.1
  rw [s.2.2.2.2,z] at y
  have h : rawIn F d.1 (val a.2) = 0 := if_neg (nonstage v)
  have other (x) (e : rawIn F d.1 x ≠ 0) : seeAt d.1 x = 0 := by
    obtain ⟨u,w⟩ := (rawCases p (List.mem_filter.mp s.2.1).1 x).resolve_left e
    rw [rawIn,if_pos u,Flow.rest] at w;bv_decide
  have k := (arrival.mp m).2.2.2
  unfold Flow.incoming at k
  rw [←Lens.linear];simp only [val,pairAt]
  rcases s.2.2.2.1 with b|b
  · rw [←b,h] at k
    rw [←b,←y,other d.2.2 (by simpa using k)];simp
  rw [←b,h] at k
  rw [←b,←y,other d.2.1 (by simpa using k)];simp

theorem allVisible (p : Valid F) (v : due F r ≤ (arrivals F r).length)
    (u : g ∈ F) (d : i ∈ usesAt F g)
    (k : block i = r) : seeAt i (val g) ≠ 0 := by
  intro n
  let P := fun h => ∃ j ∈ usesAt F h, block j = r ∧ seeAt j (val h) = 0
  obtain ⟨L,h,S,e,⟨j,w,b,z⟩,last⟩ := firstIn P F.reverse ⟨g,List.mem_reverse.mpr u,i,d,k,n⟩
  have eq : F = S.reverse ++ h::L.reverse := by have := congrArg List.reverse e;simpa using this
  have hm : h ∈ F := by rw [eq];simp
  have nz : rest j (val h) ≠ 0 := by simpa [Flow.rest,z] using Flow.nonzero p w
  obtain ⟨t,x⟩ := bitOf nz
  obtain ⟨a,c⟩ := restBit.mp x
  obtain ⟨y,f⟩ := successor (a:=(j,h)) p (t:=t) ⟨hm,w,a,c⟩
  have y1 := laterChild p eq f.1 f.2.2.2.1
  have o : block y.1 = r := (inRegion f).trans b
  apply last _ (List.mem_reverse.mp y1)
  refine ⟨y.1,f.2.1,o,nextInvisible p w z f (paid p v f.1 f.2.1 o ?_)⟩
  have q := placedView (val h) (nonstage w) y.1
  rw [show place F (val h) y.1 = j from f.2.2.2.2,z] at q
  have ch : Child h y.2 := f.2.2.2.1
  rcases ch with b|b <;> rw [b] at q <;> simp [Flow.active,tax,←q]

theorem fullStage (p : Valid F) (v : due F r ≤ (arrivals F r).length)
    (e : a ∈ arrivals F r) : signal F a ∈ stage F :=
  Classical.byContradiction fun n => allVisible p v (arrival.mp e).1 (arrival.mp e).2.1
    (arrival.mp e).2.2.1 (importedValue p e n).2.2.2.1

theorem tripleStage (p : Valid F) (m : r ∈ blocks) (v : routedCost F ≤ 91)
    (l : (arrivals F r).length = 3) (e : a ∈ arrivals F r) : signal F a ∈ stage F :=
  fullStage p (by have := dueHere p m;omega) e

end
end MC.Cut.Strip.Portals
