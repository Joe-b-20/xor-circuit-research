import ArchProtect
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
theorem blockZero (q : Global F 7 T) (l : F.length ≤ 79) : Protected F 0 7 T := by
  refine ⟨q,?_,?_⟩
  · rintro x m n ⟨j,s,z,v⟩ i a u
    exact Classical.byContradiction fun ne => n (isolated q l s z a ne m u v)
  intro x m n i a z u
  exact q.light a m n u (lit q a z)

theorem saveBlock (q : Protected F 0 7 T) (n : ¬dot 15 (nib 7 T)) :
    88 + (F.filter (spare F 0 T)).length ≤ F.length + 9 := by
  have m : member (book F 7) (nib 7 T) := by
    rw [index,spreadEq q.pos q.lane];exact List.mem_cons_of_mem _ q.st
  have nz : nib 7 T ≠ 0 := by
    intro h
    have y := MC.Cut.extract 7 q.pos T 0 (h.trans (nib0 7).symm)
    exact q.ne (by simpa [show T &&& stripe 7 = T from q.lane] using y)
  obtain ⟨f,c,v⟩ := globalTable _ (fixes _ q.pos _ q.good) _ m nz
  have r : ∀ u f : Nib, ¬dot 15 u → dot f u →
      (positions.map (repairAt 0 7 f)).sum + 4 ≤ globalCost true f := by native_decide
  have h := q.price c
  have := r _ _ n c
  omega

theorem saved (q : Protected F 0 7 T) (m : (i,g) ∈ arrivals F r) :
    g ∈ F.filter (spare F 0 T) := by
  obtain ⟨h,v,_⟩ := arrival.mp m
  have k : g ∈ chargedArms F T := seenArm q.toGlobal m
  refine List.mem_filter.mpr ⟨h,decide_eq_true ⟨nonstage v,.inr (.inl
    ⟨?_,(of_decide_eq_true (List.mem_filter.mp k).2).2⟩)⟩⟩
  intro y
  have s : i ∈ positions := (List.mem_filter.mp v).1
  have n := q.separate (tailVal (List.mem_map_of_mem h)) (nonstage v) y s (used v)
  have e : seeAt i T = 0 := by rw [←q.imports _ _ m];exact hidden q.good m
  exact lit q.toGlobal s n e

/-- One mask, no restriction on charging, entries, cancellation or forks. -/
theorem line80 (q : Global F t T) : 80 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  obtain ⟨rfl,_,odd,_,_,_,_,_,_,g,h,a,b,d⟩ := sole q (by omega)
  have x := blockZero q (by omega)
  have y := saveBlock x odd
  have u := saved x (show (2,g) ∈ arrivals F 2 by simp [a])
  have v := saved x (show (6,h) ∈ arrivals F 6 by simp [b])
  have z : 2 ≤ (F.filter (spare F 0 T)).length := subLen (show [g,h].Nodup by simp [d])
    (show [g,h] ⊆ F.filter (spare F 0 T) by simp [u,v])
  omega
end Bridge

end
end MC.Cut.Strip.Fold
