import SpanScarce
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
def EndPair (F : List Gate) (ρ : Mask → Mask) :=
  F.length = 77 ∧ (arrivals F 2).length = 2 ∧ (arrivals F 6).length = 1 ∧
  savings F ρ = 3 ∧ damages ρ 1 = 4 ∧ damages ρ 7 = 4 ∧
  ∃ X Y, Uniform F 2 7 X ∧ Uniform F 6 7 Y ∧ X ≠ Y ∧
    saturated (book F 7) (nib 7 X) ∧ nib 7 X ∈ ([3,6,9,12] : List Nib)

def EndTri (F : List Gate) (ρ : Mask → Mask) :=
  F.length = 77 ∧ (arrivals F 2).length = 3 ∧ (arrivals F 6).length = 2 ∧
  savings F ρ = 5 ∧ Ripple.changed ρ = 16 ∧
    Bridge.Triangle F 2 ∧ ∃ Y, Uniform F 6 7 Y

theorem lastLane (q : Only F 7) (u : Uniform F r t X) (c : 1 ≤ (arrivals F r).length) :
    Uniform F r 7 X := by
  obtain ⟨a,h⟩ := List.exists_mem_of_length_pos c
  have y := q.signals _ _ h;rw [u.imports _ h] at y
  exact ⟨by decide,y,u.st,u.ne,u.imports⟩

theorem endPair (p : Valid F) (q : Only F 7) (e : Edit F ρ) (l : F.length ≤ 77)
    (k : ∀ i ∈ affected F, i = 2 ∨ i = 6) (u : Uniform F 2 t X) (v : Uniform F 6 w Y)
    (a : 1 ≤ (arrivals F 2).length) (b : 1 ≤ (arrivals F 6).length)
    (c : 3 ≤ (arrivals F 2).length + (arrivals F 6).length) :
    EndPair F ρ := by
  have z := distantSavings (r:=2) (s:=6) p q e (by decide)
  have j := twoSix p q e k u (uniformPort v) a
  have y := byPorts p q e k (uniformPort u) (uniformPort v)
  rw [if_neg (by decide : ¬collision 2 6),splitBill p q e] at y
  have d := wrongSize ρ (by decide : 1 ∈ positions)
  have g := wrongSize ρ (by decide : 4 ∈ positions)
  have h := wrongSize ρ (by decide : 7 ∈ positions)
  obtain ⟨j1,j7,sd,adj⟩ := atSix p q e k u v a l (by omega)
  have A := needTwoEntries p q e (by omega) (by omega)
  have U := lastLane q u a
  have V := lastLane q v b
  refine ⟨by omega,by omega,by omega,by omega,j1,j7,X,Y,U,V,?_,sd,adj⟩
  intro eq;subst Y
  have m : Global F 7 X := by
    refine ⟨p,U.st,U.pos,U.lane,U.ne,?_⟩
    intro j g w
    rcases k _ (affectedOf p w) with rfl|rfl
    · exact U.imports _ w
    exact V.imports _ w
  have := line80 m;omega

theorem regularPair (p : Valid F) (q : Only F 7) (e : Edit F ρ) (l : F.length ≤ 77)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (u : Uniform F r t X) (v : Uniform F s w Y)
    (a : 2 ≤ (arrivals F r).length) (b : 1 ≤ (arrivals F s).length) (d : r ≠ s) :
    r = 2 ∧ s = 6 ∧ EndPair F ρ := by
  obtain ⟨A,ha⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by omega)
  obtain ⟨B,hb⟩ := List.exists_mem_of_length_pos b
  have y := (darkIndex p q ha).1
  have z := (darkIndex p q hb).1
  have h2 : r = 2 ∨ s = 2 := by
    apply Classical.byContradiction;intro h
    have := noTwo p q e k (uniformPort u) (uniformPort v) (by omega) (by omega)
    omega
  have sv : (arrivals F r).length + (arrivals F s).length ≤ savings F ρ := by
    apply distantSavings p q e
    rcases y with rfl|rfl|rfl <;> rcases z with rfl|rfl|rfl <;> first | decide | omega
  have h6 : r = 6 ∨ s = 6 := by
    apply Classical.byContradiction;intro h
    have := twoFive p q e k u v (by omega) (by omega);omega
  rcases h2 with rfl|rfl
  · obtain rfl : s = 6 := by omega
    exact ⟨rfl,rfl,endPair p q e l k u v (by omega) b (by omega)⟩
  obtain rfl : r = 6 := by omega
  have f := endPair p q e l (fun _ m => (k _ m).symm) v u b (by omega) (by omega)
  have := f.2.2.1;omega

theorem regularTriangle (p : Valid F) (q : Only F 7) (e : Edit F ρ) (l : F.length ≤ 77)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (u : Uniform F r t X) (v : Bridge.Triangle F s)
    (a : 2 ≤ (arrivals F r).length) (d : r ≠ s) :
    r = 6 ∧ s = 2 ∧ EndTri F ρ := by
  obtain ⟨b,W,h⟩ := triPort v
  obtain ⟨A,ha⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by omega)
  obtain ⟨B,hb⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F s).length by omega)
  have y := (darkIndex p q ha).1
  have z := (darkIndex p q hb).1
  have h2 : r = 2 ∨ s = 2 := by
    apply Classical.byContradiction;intro n
    have := noTwo p q e k (uniformPort u) h (by omega) (by omega);omega
  have sv : (arrivals F r).length + (arrivals F s).length ≤ savings F ρ := by
    apply distantSavings p q e
    rcases y with rfl|rfl|rfl <;> rcases z with rfl|rfl|rfl <;> first | decide | omega
  have C : ¬collision r s := by
    intro c;have := collideTriangle p q e k u v c;omega
  have h6 : r = 6 ∨ s = 6 := by unfold collision at C;omega
  have f := byPorts p q e k (uniformPort u) h
  rw [if_neg C] at f
  rcases h2 with rfl|rfl
  · obtain rfl : s = 6 := by omega
    have := twoSix p q e k u h (by omega);omega
  obtain rfl : r = 6 := by omega
  have D := splitBill p q e
  have A := wrongSize ρ (by decide : 1 ∈ positions)
  have B := wrongSize ρ (by decide : 3 ∈ positions)
  have G := wrongSize ρ (by decide : 4 ∈ positions)
  have H := wrongSize ρ (by decide : 7 ∈ positions)
  exact ⟨rfl,rfl,by omega,b,by omega,by omega,by omega,v,X,lastLane q u (by omega)⟩
end SpanX

end
end MC.Cut.Strip.Fold
