import SpanDispatch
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
theorem Two.exchange (z : Two F X Y) : Two F Y X := by
  refine ⟨z.good,z.b,z.a,Ne.symm z.sep,z.laneY,z.laneX,?_⟩
  intro x m;have h := z.flat x m;unfold plane at *;bv_decide

theorem nibNe (a : localTo 7 X) (b : localTo 7 Y) (h : X ≠ Y) : nib 7 X ≠ nib 7 Y := by
  intro e;apply h
  have s : 7 ∈ positions := by decide
  exact (spreadEq s a).symm.trans ((congrArg (Replay.spread 7) e).trans (spreadEq s b))

theorem Two.seventh (z : Two F X Y) (e : Edit F ρ) (l : F.length ≤ 76) (h : savings F ρ ≤ 4) :
    ∃ u ∈ [nib 7 X,nib 7 Y,nib 7 X ^^^ nib 7 Y], member (book F 7) u ∧
      Mono ρ 7 (Replay.spread 7 u) := by
  obtain ⟨a,_,b,_⟩ := z.active e l
  obtain ⟨k,_,_,_,_,_,_,j⟩ := z.tight e l
  have := poolSum z.good z.only e
  obtain ⟨T,m,y,n,d⟩ := oneMono z.good z.only e (show (pool F 7).length = 1 by omega)
  have s : 7 ∈ positions := by decide
  have w := d _ s (by decide)
  unfold damages at j
  obtain ⟨x,r⟩ := List.exists_mem_of_length_pos (show 0 < (wrong ρ 7).length by omega)
  obtain ⟨u,v⟩ := List.mem_filter.mp r
  have L : Harbor.diff ρ x = T := (w _ u).resolve_left (by
    intro h;unfold Harbor.diff at h;exact bne_iff_ne.mp v (by bv_decide))
  have A := z.flat.errors z.good e (foreignInfo z.good z.a).1 (foreignInfo z.good z.b).1 s u
  rw [L] at A
  refine ⟨nib 7 T,?_,has z.good m,by rwa [spreadEq s y]⟩
  rcases A with k|k|k|k
  · contradiction
  · simp [k]
  · simp [k]
  simp [k,nibXor]

def Narrow (F : List Gate) (ρ : Mask → Mask) (X Y : Mask) :=
  Two F X Y ∧ residueCase (book F 7) (nib 7 X) (nib 7 Y) 15 ∧
    Mono ρ 7 (stripe 7) ∧ savings F ρ = 4 ∧ damages ρ 1 = 4 ∧
    (pool F 0).length = 1 ∧ (pool F 3).length = 2 ∧ (pool F 7).length = 1 ∧
    15 ≤ Ripple.changed ρ ∧ 94 ≤ routedCost F ∧ 18 + Routes.absent F ≤ repeats F

theorem Two.ordered (z : Two F X Y) (e : Edit F ρ) (l : F.length ≤ 76)
    (ord : (nib 7 X).toNat < (nib 7 Y).toNat) : Narrow F ρ X Y := by
  have s : 7 ∈ positions := by decide
  have nx : nib 7 X ≠ 0 := by
    have y := nibNe z.laneX (show localTo 7 0 by simp [localTo]) z.a.1
    simpa [nib0,nib] using y
  have menu := certificate (book F 7) (fixes 7 s F z.good) (feasible z.good)
    (nib 7 X) (has z.good (foreignInfo z.good z.a).1) nx
    (nib 7 Y) (has z.good (foreignInfo z.good z.b).1) ord
  obtain ⟨a,_,b,_⟩ := z.active e l
  obtain ⟨k,h,_,v,_⟩ := z.tight e l
  have d := wrongSize ρ (by decide : 1 ∈ positions)
  have j := poolSum z.good z.only e
  rcases menu with ⟨_,_,c⟩|⟨⟨_,_,c⟩,u⟩
  · have := z.spend e _ c (fun ne => (ne rfl).elim);omega
  have y := z.spend e _ c (fun ne => (ne rfl).elim)
  obtain ⟨g,o,w,t⟩ := z.seventh e l (by omega)
  rcases u g o w with r|⟨_,_,x⟩
  · obtain ⟨j1,j2,_⟩ := two76 z l
    have : g = 15 := r.2.1
    subst g
    rw [show Replay.spread 7 15 = stripe 7 by decide] at t
    exact ⟨z,r,t,by omega,by omega,by omega,by omega,by omega,v,j1,j2⟩
  have := z.spend e _ x (fun _ => t);omega

theorem fourCases (z : Two F X Y) (l : F.length ≤ 76) (e : Edit F ρ) :
    Narrow F ρ X Y ∨ Narrow F ρ Y X := by
  have n : (nib 7 X).toNat ≠ (nib 7 Y).toNat :=
    fun h => nibNe z.laneX z.laneY z.sep (BitVec.eq_of_toNat_eq h)
  rcases Nat.lt_or_gt_of_ne n with h|h
  · exact .inl (z.ordered e l h)
  exact .inr (z.exchange.ordered e l h)
end SpanX

end
end MC.Cut.Strip.Fold
