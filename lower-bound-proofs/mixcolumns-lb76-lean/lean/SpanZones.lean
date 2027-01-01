import SpanJoin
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
theorem focus7 (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (u : r ≠ 6) (v : s ≠ 6) : damages ρ 7 = 0 := by
  apply Classical.byContradiction;intro n
  obtain ⟨i,g,h⟩ := witness p q (by decide) e (by decide : 7 ∈ positions) n
  have z := sites p q (by decide) h
  have y := k _ (affectedOf p h.1)
  obtain rfl : i = 6 := by omega
  change 6 = r ∨ 6 = s at y
  omega

theorem focus2 (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (u : r ≠ 2) (v : s ≠ 2) (d : j = 1 ∨ j = 3) : damages ρ j = 0 := by
  have a : j ∈ positions := by rcases d with rfl|rfl <;> decide
  apply Classical.byContradiction;intro n
  obtain ⟨i,g,h⟩ := witness p q (by decide) e a n
  have z := sites p q a h
  have y := k _ (affectedOf p h.1)
  obtain rfl : i = 2 := by omega
  change 2 = r ∨ 2 = s at y
  omega

theorem noTwo {V : Mask → Prop} (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (u : Port F r W) (v : Port F s V) (a : r ≠ 2) (b : s ≠ 2) :
    80 + savings F ρ ≤ F.length := by
  have z := byPorts p q e k u v
  rw [if_neg (show ¬collision r s by unfold collision;omega),splitBill p q e,
    focus2 p q e k a b (.inl rfl),focus2 p q e k a b (.inr rfl)] at z
  have d := wrongSize ρ (by decide : 4 ∈ positions)
  have h := wrongSize ρ (by decide : 7 ∈ positions)
  omega

theorem twoSix {V : Mask → Prop} (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = 2 ∨ i = 6)
    (u : Uniform F 2 t X) (v : Port F 6 V) (m : 1 ≤ (arrivals F 2).length) :
    74 + savings F ρ ≤ F.length := by
  obtain ⟨a,h⟩ := List.exists_mem_of_length_pos m
  have y := q.signals _ _ h;rw [u.imports _ h] at y
  have o : Outside F ρ := fun i b d => simplePatch p q e k (uniformPort u) v b
    (fun w => absurd w.1 (by decide))
  have z := cheapMiddle p q e u.st y u.ne (by
    intro j sj d i g l
    have b := sites p q sj l
    have c := k _ (affectedOf p l.1)
    have e : block i = i := (show ∀ i ∈ positions, ¬Portals.view i 7 → block i = i by decide)
      _ (List.mem_filter.mp (arrival.mp l.1).2.1).1 (q.dark (a:=(i,g)) p (by decide) l.1)
    have w : j = 3 ∨ j = 4 :=
      (show ∀ j ∈ positions, block j = 3 → j = 3 ∨ j = 4 by decide) _ sj d
    apply u.imports
    rw [←show block i = 2 by omega]
    exact l.1) o
  have d := wrongSize ρ (by decide : 1 ∈ positions)
  have b := wrongSize ρ (by decide : 7 ∈ positions)
  omega

theorem signalError (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (u : Uniform F r t X) (v : Uniform F s w Y)
    (a : j ∈ positions) (m : x ∈ primary (col j)) : plane X Y (Harbor.diff ρ x) := by
  apply projectedError p q e a (planeSpace X Y) _ x m
  intro i g h
  rcases k _ (affectedOf p h.1) with d|d
  · exact .inr (.inl (u.imports _ (by rw [←d];exact h.1)))
  exact .inr (.inr (.inl (v.imports _ (by rw [←d];exact h.1))))

theorem twoFive (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (u : Uniform F r t X) (v : Uniform F s w Y)
    (a : r ≠ 6) (b : s ≠ 6) : 75 + savings F ρ ≤ F.length := by
  let B := fun i => if i = 4 then 5 else damages ρ i
  have z := e.price p (B:=B) (by
    intro i si;unfold B;split
    next _ =>
      exact patchPlane (c:=true) (d:=true) si (fun _ m => haveOutput p ρ si m)
        (fun _ m => signalError p q e k u v si m) (onShelf _ _ _ (.inr u.st))
        (onShelf _ _ _ (.inr v.st)) (by simp) (by simp)
    next n =>
      have y := simplePatch p q e k (uniformPort u) (uniformPort v) si (fun w => n w.2)
      have H (x) (m : x ∈ wrong ρ i) :
          Harbor.diff ρ x ∈ ([] : List Gate).map val ++ stockFor F ρ i :=
        onShelf _ _ _ (List.mem_cons.mp (y _ (List.mem_filter.mp m).1))
      simpa using byKeys (G:=[]) (fun _ t => haveOutput p ρ si t) True.intro H)
  have y (i) := unaffected (j:=i) p q e
  have x0 := y 0 (by decide) (by decide) (by decide) (by decide)
  have x2 := y 2 (by decide) (by decide) (by decide) (by decide)
  have x5 := y 5 (by decide) (by decide) (by decide) (by decide)
  have x6 := y 6 (by decide) (by decide) (by decide) (by decide)
  have x7 := focus7 p q e k a b
  have d := wrongSize ρ (by decide : 1 ∈ positions)
  have f := wrongSize ρ (by decide : 3 ∈ positions)
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at z
  simp [B] at z
  omega
end SpanX

end
end MC.Cut.Strip.Fold
