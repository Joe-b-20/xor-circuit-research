import SpanMenu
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
variable {c n : Nat}

def dispatch (X Y : Mask) (c i : Nat) (x : Mask) :=
  if block i = 3 then mid X Y c x else if block i = 7 then tailMap X Y c x else x

theorem fixMid (X Y : Mask) (c : Nat) (z : nib 7 x = 0) : mid X Y c x = x := by
  simp [mid,double,project,z,dot]

theorem fixDispatch (X Y : Mask) (c i : Nat) (z : nib 7 x = 0) : dispatch X Y c i x = x := by
  unfold dispatch tailMap;split
  · exact fixMid X Y _ z
  split
  · exact fixMid X Y _ z
  rfl

theorem midKeeps (z : Two F X Y) (c : Nat) (s : i ∈ positions)
    (h : seeAt i x = x) : seeAt i (mid X Y c x) = mid X Y c x := by
  have a : 7 ∈ positions := by decide
  have A := (commutes a z.laneX (BitVec.ofNat 4 c) s x).trans (congrArg (project 7 X _) h)
  have B := (commutes a z.laneY (BitVec.ofNat 4 (c/16)) s x).trans (congrArg (project 7 Y _) h)
  unfold mid double;unfold seeAt at A B h ⊢;bv_decide

theorem dispatchScheme (z : Two F X Y) (e : Edit F ρ) (c : Nat) :
    Scheme F ρ (dispatch X Y c) := by
  constructor
  · intro i;exact fixDispatch _ _ _ _ (nib0 7)
  · intro i x y;unfold dispatch tailMap mid;split
    · exact doubleAdd _ _ _ _ _ _ _ _
    split
    · exact doubleAdd _ _ _ _ _ _ _ _
    rfl
  · intro i s x h;unfold dispatch tailMap;split
    · exact midKeeps z _ s h
    split
    · exact midKeeps z _ s h
    exact h
  intro x m n i s j t l r
  by_cases eq : block i = block j
  · unfold dispatch;rw [eq]
  have a := intersection z.good (by decide : 7 ∈ positions) z.only.signals s t t m n l r r
  have b : ∀ i ∈ positions, ∀ j ∈ positions, joint 7 i j j → block i ≠ block j →
      ¬Portals.view i 7 ∨ ¬Portals.view j 7 := by native_decide
  have k : nib 7 (ρ x) = 0 := by
    rcases b i s j t a eq with d|d
    · have y := touch s (by decide : 7 ∈ positions) d (ρ x)
      rwa [e.fits z.good m n _ s l] at y
    have y := touch t (by decide : 7 ∈ positions) d (ρ x)
    rwa [e.fits z.good m n _ t r] at y
  rw [fixDispatch _ _ _ _ k,fixDispatch _ _ _ _ k]

theorem Two.available (z : Two F X Y) (x : Mask) (h : x ∈ stage F) :
    member (book F 7) (nib 7 x) ∧
     (nib 7 x ≠ 0 → Replay.spread 7 (nib 7 x) = x) :=
  ⟨has z.good h,fun n => spreadEq (by decide : 7 ∈ positions)
    ((stageInfo z.good.fr).2.2.1 _ h _ (by decide) n)⟩

theorem Two.install (z : Two F X Y) (u : Nib)
    (w : priceCheck (book F 7) (nib 7 X) (nib 7 Y) u c n) :
    mid X Y c X = 0 ∧ mid X Y c Y = 0 ∧
    (if u = 0 then tailMap X Y c X = 0 ∧ tailMap X Y c Y = 0
      else tailMap X Y c (Replay.spread 7 u) = 0) ∧
    ∃ P, Build F P ∧ Installed F P (dispatch X Y c) ∧ X ^^^ Y ∈ top P ∧
      Bundle.totalCost P + damages (mid X Y c) 3 + damages (mid X Y c) 4 +
        damages (tailMap X Y c) 7 ≤ kept F + n := by
  have a : 7 ∈ positions := by decide
  unfold priceCheck at w;dsimp only at w
  rw [spreadEq a z.laneX,spreadEq a z.laneY] at w
  obtain ⟨hx,hy,t,k,g,l,all⟩ := w
  obtain ⟨P,d,j⟩ := beginBuild z.good
  have sub : stock7 (book F 7) ⊆ top P := by
    intro x m;obtain ⟨v,b,rfl⟩ := List.mem_map.mp m
    have y := (index F 7 v).mp (List.mem_filter.mp b).2
    exact List.mem_cons.mpr ((List.mem_cons.mp y).imp_right fun q => d.cover q)
  obtain ⟨Q,b,_,o,v⟩ := runList d sub g
  refine ⟨hx,hy,t,Q,b,?_,o (List.contains_iff_mem.mp l),by omega⟩
  intro i _ x h
  have r : x ∈ top Q := List.mem_cons_of_mem _ (b.cover h)
  by_cases eq : nib 7 x = 0
  · rwa [fixDispatch _ _ _ _ eq]
  have m : x ∈ stock7 (book F 7) := List.mem_map.mpr ⟨nib 7 x,
    List.mem_filter.mpr ⟨allKeys _,(z.available x h).1⟩,(z.available x h).2 eq⟩
  have t := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ m)
  unfold dispatch;split
  · exact o (List.contains_iff_mem.mp t.1)
  split
  · exact o (List.contains_iff_mem.mp t.2)
  exact r
end SpanX

end
end MC.Cut.Strip.Fold
