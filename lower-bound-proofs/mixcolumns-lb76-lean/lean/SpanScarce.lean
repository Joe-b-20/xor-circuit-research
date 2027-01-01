import SpanTriangle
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
def saturated (D : BitVec 16) (x : Nib) :=
  ∀ f : Nib, dot f x → 6 ≤ (extra D x f).length + 2 * side f

instance (D : BitVec 16) (x : Nib) : Decidable (saturated D x) := by
  unfold saturated;infer_instance

theorem rare : ∀ D : BitVec 16, atoms4.all (member D) → complete D →
    ∀ x : Nib, member D x → x ≠ 0 → saturated D x →
      x ∈ ([3,6,9,12] : List Nib) := by native_decide

theorem atSix (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = 2 ∨ i = 6)
    (u : Uniform F 2 t X) (v : Uniform F 6 w Y)
    (m : 1 ≤ (arrivals F 2).length) (l : F.length ≤ 77) (z : 3 ≤ savings F ρ) :
    damages ρ 1 = 4 ∧ damages ρ 7 = 4 ∧ saturated (book F 7) (nib 7 X) ∧
      nib 7 X ∈ ([3,6,9,12] : List Nib) := by
  have s : 7 ∈ positions := by decide
  obtain ⟨a,h⟩ := List.exists_mem_of_length_pos m
  have y := q.signals _ _ h;rw [u.imports _ h] at y
  have o : Outside F ρ := fun i b _ => simplePatch p q e k (uniformPort u) (uniformPort v) b
    (fun w => absurd w.1 (by decide))
  have d : ∀ i ∈ positions, block i = 3 → Mono ρ i X := by
    intro j sj d;apply monoOf p q e sj
    intro i g a
    have b := sites p q sj a
    have c := k _ (affectedOf p a.1)
    have r : block i = i := (darkIndex p q a.1).2.symm
    have w : j = 3 ∨ j = 4 :=
      (show ∀ j ∈ positions, block j = 3 → j = 3 ∨ j = 4 by decide) _ sj d
    apply u.imports
    rw [←show block i = 2 by omega]
    exact a.1
  have n : nib 7 X ≠ 0 := by
    intro w;have v := spreadEq s y;rw [w] at v
    exact u.ne (v.symm.trans (by decide))
  have D := wrongSize ρ (by decide : 1 ∈ positions)
  have H := wrongSize ρ (by decide : 7 ∈ positions)
  have g := midCost p q e u.st y u.ne d (l:=0)
    (fun P k => ⟨P,k,stays _,outsideReady k o,by omega⟩)
  have sat : saturated (book F 7) (nib 7 X) := by
    intro f h
    obtain ⟨P,b,im,c⟩ := supply p s u.st y f
    have a : Installed F P (midMap (project 7 X f)) := by
      intro i _ x m;unfold midMap;split
      · exact im _ m
      exact List.mem_cons_of_mem _ (b.cover m)
    obtain ⟨Q,r,w,t⟩ := (middle p q e y f).allocate p e b a
    have j := finalPrice p q e u.st h d r (outsideReady r o) w
    omega
  exact ⟨by omega,by omega,sat,rare _ (fixes 7 s F p) (feasible p) _ (has p u.st) n sat⟩

theorem needTwoEntries (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (l : damages ρ 1 ≠ 0) (h : damages ρ 3 ≠ 0) :
    2 ≤ (arrivals F 2).length := by
  have a : 1 ∈ positions := by decide
  have b : 3 ∈ positions := by decide
  obtain ⟨i,g,u⟩ := witness p q (by decide) e a l
  obtain ⟨j,k,v⟩ := witness p q (by decide) e b h
  obtain rfl : i = 2 := by have := sites p q a u;omega
  obtain rfl : j = 2 := by have := sites p q b v;omega
  have z : g ≠ k := by
    rintro rfl
    exact (show block 1 ≠ block 3 by decide)
      (exclusiveBlock p q ⟨_,a,rfl,2,u⟩ ⟨_,b,rfl,2,v⟩)
  have m : (2,g) ∈ arrivals F 2 := u.1
  have n : (2,k) ∈ arrivals F 2 := v.1
  exact subLen (show [(2,g),(2,k)].Nodup by simp [z])
    (show [(2,g),(2,k)] ⊆ arrivals F 2 by simp [m,n])
end SpanX

end
end MC.Cut.Strip.Fold
