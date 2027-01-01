import StraightBoundary
namespace MC.Cut.Strip.Fold.Triad.Straight
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
open Three95

def FromBand (F : List Gate) (t : Nat) (X : Mask) (g : Gate) : Prop :=
  ∃ r i, Fold.Band F r t X ∧ (i,g) ∈ arrivals F r

def Side (F : List Gate) (t : Nat) (X Y : Mask) (g : Gate) :=
  FromBand F t X g ∨ FromBand F t Y g

theorem FromBand.reader (p : Routes.Valid F) (h : FromBand F t X g) : NextReader F X g := by
  obtain ⟨_,_,b,m⟩ := h
  exact ReaderCount.reader p b m

theorem noChild (p : Routes.Valid F) (x : FromBand F t X g) (z : FromBand F v Z g)
    (tv : t ≠ v) (c : Child g h) (a : FromBand F t W h) : False := by
  have rx := x.reader p
  have rz := z.reader p
  obtain ⟨r,i,bx,mx⟩ := x
  obtain ⟨s,j,bz,mz⟩ := z
  obtain ⟨k,u,bw,mw⟩ := a
  have nx := Triad.nonzero bx.pos bx.lane bx.ne
  have xz : X ≠ Z := by
    intro e;apply nx;rw [e];exact other bx.pos bz.pos tv bz.lane
  have eq := ReaderCount.pairVal rx rz xz
  obtain ⟨mh,uh,bl,_⟩ := arrival.mp mw
  have up := (List.mem_filter.mp uh).1
  have usedG : usedAt F u (val g) := by
    obtain ⟨l,y⟩ := p.closed _ mh _ up (used uh)
    rcases c with e|e <;> rw [e] <;> assumption
  have rest := bw.part p up bl (tailVal (List.mem_map_of_mem rx.1)) rx.2.1 usedG
  have hide := bw.hide p mw
  have iz : Lens.window u &&& stripe t = 0 :=
    (show ∀ i ∈ positions, ∀ j ∈ positions, ¬Portals.view i j → Lens.window i &&& stripe j = 0
      by native_decide) _ up _ bx.pos hide
  have l := bx.lane;have e := bz.lane;have m := bw.lane
  have td := Portals.stripeApart bx.pos bz.pos tv
  have n := bx.ne
  have wx : W = X := by
    unfold localTo at l e m;unfold EitherZero Flow.rest seeAt at rest;bv_decide
  have h1 := bw.arm p mw
  have gn : val g ≠ W := fun eq => rx.2.1 (eq.symm ▸ bw.st)
  have gz : val h = Z := by
    unfold Child at c;unfold val;bv_decide
  exact nonstage uh (gz.symm ▸ bz.st)

theorem sideFour (p : Routes.Valid F) (bx : Fold.Band F r t X) (byy : Fold.Band F s t Y)
    (xy : X ≠ Y) (x : ρ X = 0) :
    4 ≤ (F.filter fun g => decide (Side F t X Y g)).length := by
  let U := (arrivals F r).map Prod.snd
  let V := (arrivals F s).map Prod.snd
  have a : Ripple.InStripe F r t := fun _ h => by rw [bx.imports _ h];exact bx.lane
  have b : Ripple.InStripe F s t := fun _ h => by rw [byy.imports _ h];exact byy.lane
  have nu : U.Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ m _ n h => Ripple.noDuplicate p bx.pos a m n h)
  have nv : V.Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ m _ n h => Ripple.noDuplicate p bx.pos b m n h)
  have ux (g) (m : g ∈ U) : FromBand F t X g := by
    obtain ⟨⟨i,g⟩,mm,rfl⟩ := List.mem_map.mp m
    exact ⟨r,i,bx,mm⟩
  have vy (g) (m : g ∈ V) : FromBand F t Y g := by
    obtain ⟨⟨i,g⟩,mm,rfl⟩ := List.mem_map.mp m
    exact ⟨s,i,byy,mm⟩
  have nd : (U ++ V).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nu,nv,?_⟩
    rintro g m h n rfl
    have q := (ux _ m).reader p
    have w := (vy _ n).reader p
    exact separate p bx.pos bx.lane byy.lane xy bx.st byy.st (ReaderCount.member q x)
      (q.2.2.1.imp Eq.symm Eq.symm) (w.2.2.1.imp Eq.symm Eq.symm)
  have sub : U ++ V ⊆ F.filter fun g => decide (Side F t X Y g) := by
    intro g m
    rcases List.mem_append.mp m with a|a
    · exact List.mem_filter.mpr ⟨((ux _ a).reader p).1,decide_eq_true (.inl (ux _ a))⟩
    exact List.mem_filter.mpr ⟨((vy _ a).reader p).1,decide_eq_true (.inr (vy _ a))⟩
  have := subLen nd sub
  simpa only [U,V,List.length_append,List.length_map,bx.count,byy.count] using this

end
end MC.Cut.Strip.Fold.Triad.Straight
