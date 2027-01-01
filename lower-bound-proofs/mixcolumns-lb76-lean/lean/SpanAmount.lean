import SpanCenter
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
def Outside (F : List Gate) (ρ : Mask → Mask) :=
  ∀ i ∈ positions, block i ≠ 3 → OnHand F ρ i

def Ready (P : Bundle.Plan) (ρ : Mask → Mask) :=
  ∀ i ∈ positions, block i ≠ 3 → ∀ x ∈ primary (col i), Harbor.diff ρ x ∈ top P

theorem outsideReady (b : Build F P) (h : Outside F ρ) : Ready P ρ := by
  intro i s d x m
  exact List.mem_cons.mpr ((List.mem_cons.mp (h _ s d _ m)).imp_right (fun a => b.cover a))

theorem outsidePrice (p : Valid F) (e : Edit F ρ) (q : Flat F X Y)
    (a : X ∈ stage F) (b : Y ∈ stage F) (u : localTo 7 X) (v : localTo 7 Y)
    (k : Build F P) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Ready Q ρ ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + (if Outside F ρ then 0 else 1) := by
  split
  next h => exact ⟨P,k,stays _,outsideReady k h,by omega⟩
  have l : singleLane (X ^^^ Y) := laneOf (by decide : 7 ∈ positions) ((Ripple.oneSpace 7).2 u v)
  obtain ⟨Q,y,inc,t,c⟩ := k.extendBase (List.mem_cons_of_mem _ (k.cover a))
    (List.mem_cons_of_mem _ (k.cover b)) l
  refine ⟨Q,y,inc,?_,c⟩
  intro i s _ x m
  rcases q.errors p e a b s m with z|z|z|z <;> rw [z]
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (y.cover a)
  · exact List.mem_cons_of_mem _ (y.cover b)
  exact t

def rate (ρ τ : Mask → Mask) (i : Nat) :=
  if block i = 3 then damages τ i else damages ρ i

theorem rateSum (p : Valid F) (q : Only F 7) (e : Edit F ρ) (τ : Mask → Mask) :
    (positions.map (rate ρ τ)).sum =
    damages ρ 1 + damages τ 3 + damages τ 4 + damages ρ 7 := by
  have y (i) := unaffected (j:=i) p q e
  have a := y 0 (by decide) (by decide) (by decide) (by decide)
  have b := y 2 (by decide) (by decide) (by decide) (by decide)
  have c := y 5 (by decide) (by decide) (by decide) (by decide)
  have d := y 6 (by decide) (by decide) (by decide) (by decide)
  change damages ρ 0 + (damages ρ 1 + (damages ρ 2 + (damages τ 3 +
    (damages τ 4 + (damages ρ 5 + (damages ρ 6 + (damages ρ 7 + 0))))))) = _
  omega

theorem finalPrice (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (a : T ∈ stage F) (h : dot f (nib 7 T))
    (d : ∀ i ∈ positions, block i = 3 → Mono ρ i T)
    (k : Build F P) (w : Ready P ρ)
    (z : ∀ x ∈ wires F, Stored F P ρ (midMap (project 7 T f)) x) :
    88 ≤ Bundle.totalCost P + damages ρ 1 + damages ρ 7 + 2 * side f := by
  let τ := project 7 T f
  have A (i) (s : i ∈ positions) : Makes (Bundle.stock P i) i (rate ρ τ i) := by
    have v (x) (m : x ∈ primary (col i)) : midMap τ i (ρ x) ∈ Bundle.stock P i :=
      (z x (p.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)) i s (selected m)).localAt _ s (selected m)
    unfold rate;split
    next u =>
      have out (x) (m : x ∈ primary (col i)) : τ x ∈ Bundle.stock P i := by
        have t := v x m
        rw [midMap,if_pos u] at t
        have eq : τ (ρ x) = τ x := (d _ s u).fixed h m
        rwa [eq] at t
      have keys (x) (m : x ∈ wrong τ i) :
          Harbor.diff τ x ∈ ([] : List Gate).map val ++ Bundle.stock P i := by
        apply Harbor.here P i
        unfold Harbor.diff τ project
        split
        · rw [show x ^^^ (x ^^^ T) = T by bv_decide];exact List.mem_cons_of_mem _ (k.cover a)
        · simp [top]
      simpa using (byKeys (G:=[]) out True.intro keys)
    next u =>
      have out (x) (m : x ∈ primary (col i)) : ρ x ∈ Bundle.stock P i := by
        simpa only [midMap,if_neg u] using v x m
      have keys (x) (m : x ∈ wrong ρ i) :
          Harbor.diff ρ x ∈ ([] : List Gate).map val ++ Bundle.stock P i :=
        Harbor.here P i (w _ s u _ (List.mem_filter.mp m).1)
      simpa using (byKeys (G:=[]) out True.intro keys)
  have V := k.finishOn (S:=Bundle.stock P) (B:=rate ρ τ) (fun _ _ => List.Subset.refl _) A
  rw [rateSum p q e τ] at V
  have c := midCount (nib 7 T) f
  have H : localTo 7 T := (stageInfo p.fr).2.2.1 _ a 7 (by decide)
    (by intro j;rw [j] at h;simp [dot] at h)
  rw [spreadEq (by decide : 7 ∈ positions) H] at c
  unfold τ at V
  omega
end SpanX

end
end MC.Cut.Strip.Fold
