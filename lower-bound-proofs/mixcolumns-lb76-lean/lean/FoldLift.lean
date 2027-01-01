import FoldNoThree
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
variable {o b' : Spot} {X Y : Mask}
open Classical

theorem passLow (p : Valid F) (d : dropHigh j) (u : usedAt F (j-1) x)
    (m : x ∈ wires F) (P : Mask → Prop) (px : P x)
    (back : ∀ g ∈ F, val g ∉ stage F → P (val g) → P g.1 ∧ P g.2)
    (low : ∀ g ∈ F, val g ∉ stage F → P (val g) → usedAt F (j-1) (val g) →
      val g &&& stripe j = 0) : x ∈ box (stage F) j F := by
  let A := fun x => P x → usedAt F (j-1) x → x ∈ box (stage F) j F
  suffices A x from this px u
  apply ancestors (P:=A) p.ok.1 _ _ m
  · exact fun _ y _ _ _ => (boxInfo _ _ _).1 ((stageInfo p.fr).1 y)
  intro g y f h z v
  by_cases e : val g ∈ stage F
  · exact (boxInfo _ _ _).1 e
  obtain ⟨o,k⟩ := p.closed _ y _ (prevPlain d).2 v
  obtain ⟨a,b⟩ := back _ y e z
  apply acceptAll y (f a o) (h b k) d _ p.ok.1 p.fr
  rw [(freeAt (show j = 1 ∨ j = 4 by simpa [dropHigh] using d)).2.1]
  exact low _ y e z v

theorem highEntry (p : Valid F) (d : dropHigh j) (k : block j = r)
    (m : (j-1,g) ∈ arrivals F r) (n : (j,g) ∈ arrivals F r) :
    ∃ a ∈ arrivals F r, signal F a &&& stripe j ≠ 0 := by
  apply Classical.byContradiction;intro z
  have b : val g ∈ box (stage F) j F := by
    apply passLow p d (used (arrival.mp m).2.1) (tailVal (List.mem_map_of_mem (arrival.mp m).1))
      (fun _ => True) trivial (by simp)
    intro h a v _ u
    have q : Space (fun x => x &&& stripe j = 0) := ⟨by simp,by intro x y a b;bv_decide⟩
    have y : Flow.rest (j-1) (val h) &&& stripe j = 0 := Portals.span p q
      (fun a m => Classical.byContradiction fun l => z ⟨a,m,l⟩) _ (prevPlain d).2 ((blockEq d).trans k)
      _ (tailVal (List.mem_map_of_mem a)) u v
    have L : Lens.window (j-1) &&& stripe j = 0 := by
      rcases (show j=1 ∨ j=4 by simpa [dropHigh] using d) with rfl|rfl <;> decide
    unfold Flow.rest seeAt at y;bv_decide
  have a := (List.mem_filter.mp (arrival.mp n).2.1).2
  simp [privateAt,b] at a

theorem highUser (p : Valid F) (f : affected F = [r]) (d : dropHigh j)
    (k : block j = r) (m : (j-1,g) ∈ arrivals F r) (n : (j,g) ∈ arrivals F r)
    (v : i ∈ positions) (y : usedAt F i (val g)) (w : ¬Portals.view i j) : i = j-1 := by
  by_cases h : block i = r
  · have L : ∀ j ∈ positions, dropHigh j → ∀ i ∈ positions, block i = block j →
        ¬Portals.view i j → i = j-1 := by native_decide
    exact L _ (List.mem_filter.mp (arrival.mp n).2.1).1 d _ v (h.trans k.symm) w
  have b : val g ∈ box (stage F) j F := by
    apply passLow p d (used (arrival.mp m).2.1) (tailVal (List.mem_map_of_mem (arrival.mp m).1))
      (fun x => usedAt F i x) y (fun _ m _ => p.closed _ m _ v)
    intro q a l u _
    have e := withinBlock p v (Harbor.clean f v h) (tailVal (List.mem_map_of_mem a)) l u
    have o := touch v (List.mem_filter.mp (arrival.mp n).2.1).1 w (val q)
    rw [e] at o
    simpa using MC.Cut.extract _ (List.mem_filter.mp (arrival.mp n).2.1).1 (val q) 0 (o.trans (nib0 _).symm)
  have a := (List.mem_filter.mp (arrival.mp n).2.1).2
  simp [privateAt,b] at a

end
end MC.Cut.Strip.Fold
