import FoldDuplicate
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
variable {o b' : Spot}
open Classical

theorem noPairs (p : Valid F) (f : affected F = [r]) (l : F.length ≤ 77)
    (v : arrivals F r = [a,d,o,b']) (H : ∀ k ∈ arrivals F r, signal F k ∈ stage F) :
    ¬Ripple.TwoPairs F r a d o b' := by
  rintro ⟨pair,⟨X,x,Y,y,n,A⟩,pr⟩
  obtain ⟨u,mu,w,mw,ne,_⟩ := (escape p l).2.2.2.2 _ f
  have U := A _ mu;have W := A _ mw
  have B : ¬singleLane (signal F u ^^^ signal F w) := by
    rw [show signal F u ^^^ signal F w = X ^^^ Y by bv_decide];exact n
  have L (k) (m : k ∈ arrivals F r) : plane (signal F u) (signal F w) (signal F k) := by
    have := A _ m;unfold plane;bv_decide
  let G := F.filter (zeroGate F (signal F u) (signal F w))
  have cap : G.length ≤ 3 := planeSmall p f (Ripple.pairedOnly p f l) mu mw (H _ mu) (H _ mw) B L l
  have sub : (arrivals F r).map Prod.snd ⊆ G := by
    intro g h;obtain ⟨k,m,rfl⟩ := List.mem_map.mp h
    exact directZero p m (H _ m) (L _ m)
  have inc (k) (m : k ∈ arrivals F r) : k.2 ∈ G := sub (List.mem_map_of_mem m)
  obtain ⟨j,g,dj,k,m,h⟩ := duplicateEntry p (by simp [v] : (arrivals F r).length = 4) sub cap
  obtain ⟨s,ms,q⟩ := highEntry p dj k m h
  obtain ⟨t,mt,ts,eq⟩ := mate p v pair ms
  have j1 : j ∈ positions := (List.mem_filter.mp (arrival.mp h).2.1).1
  have lane : localTo j (signal F s) :=
    (stageInfo p.fr).2.2.1 _ (H _ ms) j j1 (fun y => q (by simpa using MC.Cut.extract j j1 (signal F s) 0 (y.trans (nib0 j).symm)))
  have low (b) (a : b ∈ arrivals F r) (e : signal F b = signal F s) : b.1 = j-1 := by
    have i1 := (List.mem_filter.mp (arrival.mp a).2.1).1
    have v := hidden p a;rw [e] at v
    have tab : ∀ j ∈ positions, dropHigh j → ∀ i ∈ positions, block i = block j →
        ¬Portals.view i j → i = j-1 := by native_decide
    apply tab _ j1 dj _ i1 ((arrival.mp a).2.2.1.trans k.symm)
    intro u;rw [viewLaw i1 j1 lane,if_pos u] at v;exact (arrival.mp ms).2.2.2 v
  have st : s.2 ≠ t.2 := fun e => ts (Prod.ext ((low t mt eq).trans (low s ms rfl).symm) e.symm)
  have diff : signal F (j,g) ≠ signal F s := by
    intro e
    have q1 := low _ h e
    change j = j-1 at q1
    have y : j = 1 ∨ j = 4 := by simpa [dropHigh] using dj
    omega
  have gs : g ≠ s.2 := Harbor.distinct p h ms (H _ h) (H _ ms) diff
  have gt : g ≠ t.2 := Harbor.distinct p h mt (H _ h) (H _ mt) (by rwa [eq])
  have attr (b) (u : b ∈ arrivals F r) : b.2 = g ∨ localTo j (signal F b) := by
    by_cases c : b.2 = g
    · exact .inl c
    right
    have cases' : b.2 = s.2 ∨ b.2 = t.2 := by
      apply Classical.byContradiction;intro e
      have se : b.2 ≠ s.2 := fun q => e (.inl q)
      have te : b.2 ≠ t.2 := fun q => e (.inr q)
      have d1 : [b.2,g,s.2,t.2].Nodup := by simp [se,te,c,gs,gt,st]
      have gg : g ∈ G := inc _ h
      have y := subLen d1 (show [b.2,g,s.2,t.2] ⊆ G by simp [inc _ u,inc _ ms,inc _ mt,gg])
      change 4 ≤ G.length at y;omega
    have z : signal F b = signal F s := by
      apply Classical.byContradiction;intro z
      exact cases'.elim (Harbor.distinct p u ms (H _ u) (H _ ms) z)
        (Harbor.distinct p u mt (H _ u) (H _ mt) (by rwa [eq]))
    rwa [z]
  obtain ⟨ρ,e⟩ := editExists p
  have := narrowDamage p f e dj k m h H attr
  have y1 := pr ρ e;omega

end
end MC.Cut.Strip.Fold
