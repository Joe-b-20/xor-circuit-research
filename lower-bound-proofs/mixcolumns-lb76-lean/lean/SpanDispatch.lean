import SpanMaps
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

def goal (X Y : Mask) (c : Nat) (ρ : Mask → Mask) (i : Nat) :=
  if block i = 3 then mid X Y c else if block i = 7 then tailMap X Y c else ρ

theorem erasePlane (a : mid X Y c X = 0) (b : mid X Y c Y = 0)
    (d : plane X Y x) : mid X Y c x = 0 := by
  rcases d with v|v|v|v <;> rw [v]
  · exact fixMid _ _ _ (nib0 7)
  · exact a
  · exact b
  unfold mid at *;rw [doubleAdd,a,b];simp

theorem eraseDelta (k : mid X Y c (Harbor.diff ρ x) = 0) :
    mid X Y c (ρ x) = mid X Y c x := by
  unfold Harbor.diff mid at k;rw [doubleAdd] at k
  unfold mid;bv_decide

theorem costKey (X Y : Mask) (c : Nat) (x : Mask) :
    plane X Y (Harbor.diff (mid X Y c) x) := by
  unfold Harbor.diff mid double project plane
  split <;> split <;> bv_decide

theorem Two.recover (z : Two F X Y) (e : Edit F ρ)
    (a : mid X Y c X = 0) (b : mid X Y c Y = 0)
    (h : ∀ x ∈ primary (col 7), tailMap X Y c (Harbor.diff ρ x) = 0)
    (s : i ∈ positions) (m : x ∈ primary (col i)) :
    dispatch X Y c i (ρ x) = goal X Y c ρ i x ∧
      plane X Y (Harbor.diff (goal X Y c ρ i) x) := by
  have k := z.flat.errors z.good e (foreignInfo z.good z.a).1 (foreignInfo z.good z.b).1 s m
  unfold dispatch goal;split
  · exact ⟨eraseDelta (erasePlane a b k),costKey _ _ _ _⟩
  split
  next v =>
    obtain rfl : i = 7 := (show ∀ i ∈ positions, block i = 7 → i = 7 by decide) _ s v
    exact ⟨eraseDelta (h _ m),costKey _ _ _ _⟩
  exact ⟨rfl,k⟩

theorem Two.spend (z : Two F X Y) (e : Edit F ρ)
    (u : Nib) (w : priceCheck (book F 7) (nib 7 X) (nib 7 Y) u c n)
    (mono : u ≠ 0 → Mono ρ 7 (Replay.spread 7 u)) :
    88 + savings F ρ ≤ F.length + damages ρ 1 + n := by
  obtain ⟨a,b,t,P,d,ins,wxy,cost⟩ := z.install u w
  have tail (x) (m : x ∈ primary (col 7)) : tailMap X Y c (Harbor.diff ρ x) = 0 := by
    split at t
    · exact erasePlane t.1 t.2 (z.flat.errors z.good e (foreignInfo z.good z.a).1
        (foreignInfo z.good z.b).1 (by decide : 7 ∈ positions) m)
    next y =>
      rcases mono y _ m with h|h <;> rw [h]
      · exact fixMid _ _ _ (nib0 7)
      exact t
  obtain ⟨Q,g,inc,r,v⟩ := (dispatchScheme z e c).allocateMore z.good e d ins
  let B := fun i => damages (goal X Y c ρ i) i
  have jobs (i) (s : i ∈ positions) : Makes (Bundle.stock Q i) i (B i) := by
    have out (x) (m : x ∈ primary (col i)) : goal X Y c ρ i x ∈ Bundle.stock Q i := by
      rw [←(z.recover e a b tail s m).1]
      exact (r x (z.good.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)) _ s (selected m)).localAt _ s (selected m)
    have key (x) (m : x ∈ wrong (goal X Y c ρ i) i) :
        Harbor.diff (goal X Y c ρ i) x ∈ ([] : List Gate).map val ++ Bundle.stock Q i := by
      apply Harbor.here Q i
      rcases (z.recover e a b tail s (List.mem_filter.mp m).1).2 with h|h|h|h <;> rw [h]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (g.cover (foreignInfo z.good z.a).1)
      · exact List.mem_cons_of_mem _ (g.cover (foreignInfo z.good z.b).1)
      exact inc wxy
    simpa [B] using (byKeys (G:=[]) out True.intro key)
  have h := g.finishOn (S:=Bundle.stock Q) (B:=B) (fun _ _ => List.Subset.refl _) jobs
  have y (i) := unaffected (j:=i) z.good z.only e
  have x0 := y 0 (by decide) (by decide) (by decide) (by decide)
  have x2 := y 2 (by decide) (by decide) (by decide) (by decide)
  have x5 := y 5 (by decide) (by decide) (by decide) (by decide)
  have x6 := y 6 (by decide) (by decide) (by decide) (by decide)
  change 88 ≤ Bundle.totalCost Q + (damages ρ 0 + (damages ρ 1 + (damages ρ 2 +
    (damages (mid X Y c) 3 + (damages (mid X Y c) 4 + (damages ρ 5 + (damages ρ 6 +
    (damages (tailMap X Y c) 7 + 0)))))))) at h
  omega
end SpanX

end
end MC.Cut.Strip.Fold
