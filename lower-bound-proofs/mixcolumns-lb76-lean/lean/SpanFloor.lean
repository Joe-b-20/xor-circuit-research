import SpanEdge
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
def Seven (F : List Gate) := ∀ r, Ripple.InStripe F r 7

theorem sevenIff (p : Valid F) : Seven F ↔ Only F 7 := by
  refine ⟨?_,fun q => q.signals⟩
  intro h x f
  obtain ⟨n,r,a,m,w⟩ := f
  have y := h r a m
  have u : signal F a ∈ stage F := by
    apply Classical.byContradiction;intro z
    obtain ⟨eq,l,b,_⟩ := importedValue p m z
    rw [eq] at y
    exact nonstage (arrival.mp m).2.1 (keepAll (arrival.mp m).1 l b
      (laneOf (by decide : 7 ∈ positions) y) p.ok.1 p.fr)
  have t : signal F a = x := by
    have b := singleRaw p m u
    unfold Portals.signal Flow.incoming
    rcases b with ⟨z,k⟩|⟨z,k⟩ <;> rcases w with d|d <;> bv_decide
  rwa [t] at y

theorem classify93 (p : Valid F) (q : Seven F) (l : F.length ≤ 77)
    (c : routedCost F ≤ 93) (e : Edit F ρ) :
    routedCost F = 93 ∧ ((∀ i ∈ affected F, i = 2 ∨ i = 6) ∧
      ((EndPair F ρ ∧ Forked F 6 ∧ ¬Forked F 2) ∨ (EndTri F ρ ∧ ¬Forked F 6))) := by
  obtain ⟨a,_,_,_,r,s,b,t,X,u,nf,h⟩ := boundary93 p (by omega) c
  have z := (sevenIff p).mp q
  have m : Uniform F r t X := ⟨u.pos,u.lane,u.st,u.ne,u.imports⟩
  have g : 2 ≤ (arrivals F r).length := Nat.le_of_eq u.count.symm
  refine ⟨a,?_⟩
  rcases h with ⟨d,j,_,w,_⟩|v|⟨Y,v,_,fk,lo,_⟩
  · have y : d ∈ arrivals F s := by simp [j]
    have t := onStage p z y
    rw [w] at t
    exact (nonstage (arrival.mp y).2.1 t).elim
  · obtain ⟨rfl,rfl,o⟩ := regularTriangle p z e l b.cover m v g b.rs
    exact ⟨fun i h => (b.cover _ h).symm,.inr ⟨o,nf⟩⟩
  obtain ⟨rfl,rfl,o⟩ := regularPair p z e l b.cover m v g lo b.rs
  exact ⟨b.cover,.inl ⟨o,fk,nf⟩⟩

theorem floor77 (p : Valid F) (q : Seven F) (c : routedCost F ≤ 93) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro h
  obtain ⟨ρ,e⟩ := editExists p
  obtain ⟨_,_,⟨b,_⟩|⟨b,_⟩⟩ := classify93 p q (by omega) c e <;> have := b.1 <;> omega

theorem escape (p : Valid F) (l : F.length ≤ 76) :
    94 ≤ routedCost F ∨ (routedCost F = 93 ∧ ∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (signal F a)) := by
  by_cases d : 94 ≤ routedCost F
  · exact .inl d
  have z := short79 p (by omega)
  refine .inr ⟨by omega,?_⟩
  apply Classical.byContradiction;intro n
  have q : Seven F := fun r a m => Classical.byContradiction (fun b => n ⟨r,a,m,b⟩)
  have := floor77 p q (by omega);omega

theorem two76 (z : Two F X Y) (l : F.length ≤ 76) :
    94 ≤ routedCost F ∧ 18 + Routes.absent F ≤ repeats F ∧
    ∀ ρ, Edit F ρ →
      2 ≤ (pool F 3).length ∧ 4 ≤ savings F ρ ∧ savings F ρ ≤ 5 ∧
      15 ≤ Ripple.changed ρ ∧ 3 ≤ damages ρ 1 ∧ 3 ≤ damages ρ 3 ∧
      3 ≤ damages ρ 4 ∧ 3 ≤ damages ρ 7 := by
  have n : 94 ≤ routedCost F := by
    apply Nat.le_of_not_gt;intro k
    have := floor77 z.good z.only.signals (by omega);omega
  refine ⟨n,?_,fun _ e => z.tight e l⟩
  have := Routes.balance F
  omega
end SpanX

end
end MC.Cut.Strip.Fold
