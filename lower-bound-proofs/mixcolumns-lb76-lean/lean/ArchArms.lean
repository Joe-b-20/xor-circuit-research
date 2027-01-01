import ArchPlane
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

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
def InPlane (F : List Gate) (X Y : Mask) := ∀ r, ∀ a ∈ arrivals F r, plane X Y (signal F a)

theorem readsSignal (p : Valid F) (m : a ∈ arrivals F r) (l : signal F a ∈ stage F) :
    a.2 ∈ chargedArms F (signal F a) := by
  refine List.mem_filter.mpr ⟨(arrival.mp m).1,decide_eq_true ⟨nonstage (arrival.mp m).2.1,?_⟩⟩
  have h := singleRaw p m l
  unfold readsMask Portals.signal Flow.incoming
  rcases h with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v]

theorem freeEntry (p : Valid F) (z : InPlane F X Y) (m : a ∈ arrivals F r) :
    a.2 ∈ F.filter (zeroGate F X Y) := by
  refine List.mem_filter.mpr ⟨(arrival.mp m).1,decide_eq_true ⟨nonstage (arrival.mp m).2.1,?_⟩⟩
  have h := z _ _ m
  by_cases u : signal F a ∈ stage F
  · have k := (of_decide_eq_true (List.mem_filter.mp (readsSignal p m u)).2).2
    rcases k with e|e
    · rw [e];exact .inl h
    rw [e];exact .inr (.inl h)
  exact .inr (.inr ((importedValue p m u).1 ▸ h))

theorem nextFree (p : Valid F) (m : a ∈ arrivals F r) (e : plane X Y (val a.2))
    (y : Flow.rest a.1 (val a.2) ≠ 0) : 2 ≤ (F.filter (zeroGate F X Y)).length := by
  obtain ⟨t,w⟩ := bitOf y
  obtain ⟨j,h⟩ := successor (a:=a) (t:=t) p
    ⟨(arrival.mp m).1,(arrival.mp m).2.1,restBit.mp w⟩
  have u : a.2 ∈ F.filter (zeroGate F X Y) := List.mem_filter.mpr
    ⟨(arrival.mp m).1,decide_eq_true ⟨nonstage (arrival.mp m).2.1,.inr (.inr e)⟩⟩
  have ch : Child a.2 j.2 := h.2.2.2.1
  have v : j.2 ∈ F.filter (zeroGate F X Y) := by
    refine List.mem_filter.mpr ⟨h.1,decide_eq_true ⟨nonstage h.2.1,?_⟩⟩
    rcases ch with eq|eq
    · left;rwa [←eq]
    right;left;rwa [←eq]
  have ne : a.2 ≠ j.2 := by
    intro eq;rw [←eq] at ch;exact irreflexive p (arrival.mp m).1 ch
  exact subLen (show [a.2,j.2].Nodup by simp [ne])
    (show [a.2,j.2] ⊆ F.filter (zeroGate F X Y) by simp [u,v])

theorem fewFree (p : Valid F) (z : InPlane F X Y) (k : (F.filter (zeroGate F X Y)).length ≤ 1)
    (m : a ∈ arrivals F r) : signal F a ∈ stage F ∧
      ∀ s, ∀ d ∈ arrivals F s, signal F d = signal F a := by
  have st {i : Nat} {g : Spot} (w : g ∈ arrivals F i) : signal F g ∈ stage F := by
    apply Classical.byContradiction;intro u
    obtain ⟨eq,_,_,e,_⟩ := importedValue p w u
    have h := z _ _ w;rw [eq] at h
    have := nextFree p w h (by simpa [Flow.rest,e] using Flow.nonzero p (arrival.mp w).2.1)
    omega
  refine ⟨st m,?_⟩
  intro s d n
  have eq : a.2 = d.2 := by
    apply Classical.byContradiction;intro ne
    have h : 2 ≤ (F.filter (zeroGate F X Y)).length :=
      subLen (show [a.2,d.2].Nodup by simp [ne]) (show [a.2,d.2] ⊆ F.filter (zeroGate F X Y) by
        simp [freeEntry p z m,freeEntry p z n])
    omega
  apply Classical.byContradiction;intro ne
  have b := readsSignal p m (st m)
  have c := readsSignal p n (st n)
  rw [←eq] at c
  have E := commonArm (Ne.symm ne) b c
  have H : plane X Y (val a.2) := by rw [E];exact (planeSpace X Y).2 (z _ _ m) (z _ _ n)
  have L := hidden p m
  obtain ⟨i,v,l⟩ := laneStage p (st n) (arrival.mp n).2.2.2
  have W : seeAt a.1 (signal F d) = 0 ∨ seeAt a.1 (signal F d) = signal F d := by
    rw [viewLaw (List.mem_filter.mp (arrival.mp m).2.1).1 v l];split <;> simp
  have d1 : signal F a ≠ 0 := (arrival.mp m).2.2.2
  have u : Flow.rest a.1 (val a.2) ≠ 0 := by unfold Flow.rest;rw [E];unfold seeAt at L W ⊢;bv_decide
  have := nextFree p m H u
  omega
end Bridge

end
end MC.Cut.Strip.Fold
