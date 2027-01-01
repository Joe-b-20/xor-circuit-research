import SpanCross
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
/-- Two blocks may each use a different fixed mask with unrestricted multiplicity. -/
def Twin (F : List Gate) :=
  ∃ r s X Y, r ≠ s ∧ r ∈ affected F ∧ s ∈ affected F ∧
    (∀ i ∈ affected F, i = r ∨ i = s) ∧ Uniform F r 7 X ∧ Uniform F s 7 Y

theorem bothSmall (p : Valid F) (q : Only F 7) (e : Edit F ρ) (l : F.length ≤ 76)
    (k : ∀ i ∈ affected F, i = 2 ∨ i = 6)
    (u : Uniform F 2 7 X) (v : Uniform F 6 7 Y) (a : 1 ≤ (arrivals F 2).length)
    (b : 1 ≤ (arrivals F 6).length) : False := by
  have y := byPorts p q e k (uniformPort u) (uniformPort v)
  rw [if_neg (by decide : ¬collision 2 6),splitBill p q e] at y
  have m := distantSavings (r:=2) (s:=6) p q e (by decide)
  have d := wrongSize ρ (by decide : 1 ∈ positions)
  have f := wrongSize ρ (by decide : 3 ∈ positions)
  have g := wrongSize ρ (by decide : 4 ∈ positions)
  have h := wrongSize ρ (by decide : 7 ∈ positions)
  have t := twoSix p q e k u (uniformPort v) a
  have := needTwoEntries p q e (by omega) (by omega)
  omega

theorem twin77 (p : Valid F) (v : Twin F) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  obtain ⟨r,s,X,Y,d,h1,h2,k,u,v⟩ := v
  obtain ⟨ρ,e⟩ := editExists p
  have h : Seven F := by
    intro j a m
    rcases k _ (affectedOf p m) with t|t
    · rw [t] at m;rw [u.imports _ m];exact u.lane
    rw [t] at m;rw [v.imports _ m];exact v.lane
  have q := (sevenIff p).mp h
  have y := darkBlock p q h1
  have z := darkBlock p q h2
  obtain ⟨g,m⟩ := entryAt p h1
  obtain ⟨b,n⟩ := entryAt p h2
  have j := List.length_pos_of_mem m
  have f := List.length_pos_of_mem n
  have i2 : r = 2 ∨ s = 2 := by
    apply Classical.byContradiction;intro t
    have := noTwo p q e k (uniformPort u) (uniformPort v) (by omega) (by omega);omega
  have sv : (arrivals F r).length + (arrivals F s).length ≤ savings F ρ := by
    apply distantSavings p q e
    rcases y with rfl|rfl|rfl <;> rcases z with rfl|rfl|rfl <;> first | decide | omega
  have i6 : r = 6 ∨ s = 6 := by
    apply Classical.byContradiction;intro t
    have := twoFive p q e k u v (by omega) (by omega);omega
  rcases i2 with rfl|rfl
  · obtain rfl : s = 6 := by omega
    exact bothSmall p q e (by omega) k u v j f
  obtain rfl : r = 6 := by omega
  exact bothSmall p q e (by omega) (fun _ m => (k _ m).symm) v u f j

theorem allCapacity (p : Valid F) (q : Seven F) (l : F.length ≤ 76) :
    94 ≤ routedCost F ∧ 18 + Routes.absent F ≤ repeats F ∧ ¬Twin F ∧
      (Independent3 F ∨ ∃ X Y, Two F X Y) := by
  have n : 94 ≤ routedCost F := by
    apply Nat.le_of_not_gt;intro k;have := floor77 p q (by omega);omega
  have := Routes.balance F
  refine ⟨n,by omega,fun v => by have := twin77 p v;omega,?_⟩
  rcases ranks p (by omega) with h|⟨X,Y,w,a,b,d,_,_,_,f,_⟩
  · exact .inl h
  have h := (sevenIff p).mp q
  exact .inr ⟨X,Y,p,a,b,d,h _ a,h _ b,f⟩
end SpanX

end
end MC.Cut.Strip.Fold
