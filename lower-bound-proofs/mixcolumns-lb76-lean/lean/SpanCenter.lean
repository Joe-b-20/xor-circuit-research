import SpanCatalog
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

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
def midMap (τ : Mask → Mask) (i : Nat) (x : Mask) := if block i = 3 then τ x else x

theorem centered (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (si : i ∈ positions) (sj : j ∈ positions) (d : block i = 3) (v : block j ≠ 3)
    (m : x ∈ wires F) (n : x ∉ stage F) (l : usedAt F i x) (r : usedAt F j x) :
    nib 7 (ρ x) = 0 := by
  have y := intersection p (by decide : 7 ∈ positions) q.signals si sj sj m n l r r
  have c : ∀ i ∈ positions, ∀ j ∈ positions, block i = 3 → block j ≠ 3 →
      joint 7 i j j → ¬Portals.view j 7 := by native_decide
  have k := touch sj (by decide : 7 ∈ positions) (c _ si _ sj d v y) (ρ x)
  rwa [e.fits p m n _ sj r] at k

theorem middle (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (a : localTo 7 T) (f : Nib) : Scheme F ρ (midMap (project 7 T f)) := by
  have y : 7 ∈ positions := by decide
  constructor
  · intro i;simp [midMap,project,nib0,dot]
  · intro i x y;unfold midMap;split
    · exact add _ _ _ _ _
    rfl
  · intro i s x h;unfold midMap;split
    · rw [commutes y a f s x,h]
    exact h
  intro x m n i s j t l r;unfold midMap
  split <;> rename_i d <;> split <;> rename_i v
  · rfl
  · simp [project,centered p q e s t d v m n l r,dot]
  · simp [project,centered p q e t s v d m n r l,dot]
  rfl

def OnHand (F : List Gate) (ρ : Mask → Mask) (i : Nat) :=
  ∀ x ∈ primary (col i), Harbor.diff ρ x ∈ (0:Mask)::stage F

def Mono (ρ : Mask → Mask) (i : Nat) (T : Mask) :=
  ∀ x ∈ primary (col i), EitherZero T (Harbor.diff ρ x)

theorem Mono.hand (z : Mono ρ i T) (a : T ∈ stage F) : OnHand F ρ i := by
  intro x m
  rcases z x m with h|h <;> rw [h]
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ a

theorem Mono.fixed (z : Mono ρ i T) (h : dot f (nib 7 T)) (m : x ∈ primary (col i)) :
    project 7 T f (ρ x) = project 7 T f x := by
  have a : project 7 T f (Harbor.diff ρ x) = 0 := by
    rcases z x m with d|d <;> rw [d] <;> simp [project,nib0,dot] <;> simp_all [dot]
  unfold Harbor.diff at a;rw [add] at a;bv_decide

theorem unaffected (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (s : j ∈ positions) (a : j ≠ 1) (b : block j ≠ 3) (c : j ≠ 7) : damages ρ j = 0 := by
  apply Classical.byContradiction;intro n
  obtain ⟨i,g,h⟩ := witness p q (by decide) e s n
  have y := sites p q s h
  have : j = 3 ∨ j = 4 := by omega
  rcases this with rfl|rfl <;> exact b (by decide)

theorem splitBill (p : Valid F) (q : Only F 7) (e : Edit F ρ) :
    Ripple.changed ρ = damages ρ 1 + damages ρ 3 + damages ρ 4 + damages ρ 7 := by
  unfold Ripple.changed
  rw [show positions = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have y (i) := unaffected (j:=i) p q e
  have a := y 0 (by decide) (by decide) (by decide) (by decide)
  have b := y 2 (by decide) (by decide) (by decide) (by decide)
  have c := y 5 (by decide) (by decide) (by decide) (by decide)
  have d := y 6 (by decide) (by decide) (by decide) (by decide)
  omega
end SpanX

end
end MC.Cut.Strip.Fold
