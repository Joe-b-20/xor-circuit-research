import MarkTrace
import CommonClosure
import MixedCatalog
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes MC.Side.Optimal
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {F L : List Gate} {i j : Nat} {b : Nib} {f : Nib → Nib}
variable {x : Mask} {H : List MC.Side.Val}

/-- Every nonzero nonunit j value on a wire occurs at an actual output
whose i nibble vanishes. The helper catalogue rules out the other lows. -/
theorem jointLowWitness (p : Valid F) (s : Triple.Pair i j)
    (o : Opt H) (cl : ClosedOn F i j f H) (m : x ∈ wires F)
    (n : nib j x ≠ 0) (nu : nib j x ∉ [1,2,4,8]) :
    ∃ w ∈ wires F, nib j w = nib j x ∧ nib i w = 0 := by
  have eq : MC.Side.Optimal.low (Triple.tuned j i f x) = nib j x := by
    unfold MC.Side.Optimal.low Triple.tuned
    bv_decide
  have get : ∃ t ∈ MC.Side.targets, MC.Side.Optimal.low t = nib j x := by
    rcases List.mem_append.mp (cl _ m) with u|u
    · rcases List.mem_append.mp u with a|a
      · have tab : ∀ t ∈ MC.Side.base, MC.Side.Optimal.low t = 0 ∨
            MC.Side.Optimal.low t ∈ [1,2,4,8] := by native_decide
        have h := tab _ a
        rw [eq] at h
        exact (nu (h.resolve_left n)).elim
      exact ⟨_,a,eq⟩
    have h := MC.Side.Optimal.labels o u
    rw [eq] at h
    exact h.resolve_left nu
  obtain ⟨t,mt,et⟩ := get
  have joint : ∀ v ∈ MC.Side.targets,
      (MC.Side.Optimal.low v,(0 : Nib)) ∈ outputs.map (fun w => (nib j w,nib i w)) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  obtain ⟨w,mw,q⟩ := List.mem_map.mp (joint _ mt)
  obtain ⟨a,d⟩ := Prod.mk.inj q
  exact ⟨w,p.ok.2 _ mw,a.trans et,d⟩

/-- If no marked signal enters at this j value, trace the marked wire
and an unmarked target back separately. Distinct marks would require
distinct producing gates at the same nonzero j value. -/
theorem markCover (p : Valid F) (s : Triple.Pair i j)
    (cover : (transfers F j).map (signal i j) ⊆ nibSums (L.map (signal i j)))
    (mb : b ∈ L.map (signal i j)) (o : Opt H) (cl : ClosedOn F i j f H)
    (uniq : ∀ g ∈ F, nib j g.1 ≠ 0 → nib j g.2 ≠ 0 → nib j (val g) ≠ 0 →
      ∀ h ∈ F, nib j h.1 ≠ 0 → nib j h.2 ≠ 0 → nib j (val h) = nib j (val g) → h = g)
    (nu : ∀ g ∈ F, nib j g.1 ≠ 0 → nib j g.2 ≠ 0 → nib j (val g) ≠ 0 →
      nib j (val g) ∉ [1,2,4,8]) :
    ∀ x ∈ wires F, nib j x ≠ 0 → nibChi (L.map (signal i j)) b (nib i x) →
      ∃ a ∈ transfers F j, label j a = nib j x ∧
        nibChi (L.map (signal i j)) b (signal i j a) := by
  intro x m n c
  apply Classical.byContradiction
  intro absent
  have no (a) (ma : a ∈ transfers F j) (e : label j a = nib j x) :
      nibChi (L.map (signal i j)) b (signal i j a) = false :=
    Bool.eq_false_iff.mpr (fun d => absent ⟨a,ma,e,d⟩)
  rcases traceNibChi p s cover mb m rfl n no with h|⟨g,mg,u,v,e,d⟩
  · simp [c] at h
  have nz : nib j (val g) ≠ 0 := fun z => n (e.symm.trans z)
  have unit : nib j x ∉ [1,2,4,8] := by rw [←e];exact nu g mg u v nz
  obtain ⟨w,mw,ew,zw⟩ := jointLowWitness p s o cl m n unit
  rcases traceNibChi p s cover mb mw ew n no with h|⟨a,ma,r,t,k,q⟩
  · exact unit h.1
  rw [uniq g mg u v nz a ma r t (k.trans e.symm),d,c,zw,nibChiZero] at q
  contradiction

end MC.Cut.Strip.Fold.Triad.TwoGap
