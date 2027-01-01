import LightFrame
namespace MC.Cut.Strip.Fold.Triad.Three95
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- Erasing two straight masks plus one further stage operand costs at
most eleven net gates. Together the two straight blocks contribute four
distinct credits, even when they share a physical reader. -/
theorem allOnOneSpan (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (s : t ∈ positions) (n : t ≠ 7) (x : localTo t X) (y : localTo t Y) (z : localTo t Z)
    (cover : Vanish F X Y Z) (u : TwoReaders F X) : Charge F 10 := by
  have a := x;have b := y;have c := z
  have yz : Y ≠ Z := fun e => ind.2.2.2.2 (.inr (.inr (.inl e.symm)))
  have A := spreadEq s a;have B := spreadEq s b;have C := spreadEq s c
  obtain ⟨ne,k⟩ := ind.2.2.2
  unfold Portals.plane at k
  have m : X ≠ Z := by bv_decide
  have o : X ^^^ Y ^^^ Z ≠ 0 := by bv_decide
  have l := Ripple.oneSpace t
  have j := nonzero s (l.add (l.add a b) c) o
  rw [nibXor,nibXor] at j
  obtain ⟨f,v,h,⟨d,g,i⟩,out⟩ := chooseAxis t s _ _ _
    (nonzero s a ind.1.1) (nonzero s b ind.2.1.1) (nonzero s c ind.2.2.1.1)
    (fun e => ne (A.symm.trans ((congrArg (spread t) e).trans B)))
    (fun e => m (A.symm.trans ((congrArg (spread t) e).trans C)))
    (fun e => yz (B.symm.trans ((congrArg (spread t) e).trans C))) j
  have zero : squash t f v X = 0 ∧ squash t f v Y = 0 ∧ squash t f v Z = 0 := by
    simp only [squash,d,g,i,Bool.false_eq_true,↓reduceIte,erase]
    unfold localTo at a b c;bv_decide
  obtain ⟨P,w,inc,sup,cost⟩ := ReaderCount.buildCube p ind s a b c
  have diff : Delta P (squash t f v) := by
    intro x
    have e := out (nib t x)
    rw [A,B,C,projectPart s] at e
    rw [show squash t f v x ^^^ x = (x &&& stripe t) ^^^ (if dot f (nib t x) then spread t v else 0)
      by unfold squash erase;bv_decide]
    exact sup e
  have lin := squashLin s f v
  have pr := cubePrice t s n f v
  have save : 2 ≤ (F.filter (freeMap F (squash t f v))).length := by
    obtain ⟨k,h,ne,m,n⟩ := u
    have l := List.mem_filter.mpr ⟨m.1,ReaderCount.charge zero.1 m⟩
    have r := List.mem_filter.mpr ⟨n.1,ReaderCount.charge zero.1 n⟩
    exact subLen (show [k,h].Nodup by simp [ne])
      (show [k,h] ⊆ F.filter (freeMap F (squash t f v)) by simp [l,r])
  exact closed p lin w (squashImages p w s inc h) (single diff)
    (cover _ lin zero.1 zero.2.1 zero.2.2) (by omega)

namespace Frame
variable (q : Frame F r s k t u X Y)
include q

theorem ordinaryTriple (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7) (d : X ≠ Y)
    (vs : v ∈ positions) (lz : localTo v Z) (fz : Foreign F Z) (all : Vanish F X Y Z) :
    False := by
  apply noCheap q.small
  have save : ThreeFree F X Y Z := by
    intro ρ x y z
    have := ReaderCount.three q.ok d (bandReaders q.ok q.bx) (bandReaders q.ok q.byy) x y
    exact this
  have z := RankEdit.Pair.present q.ok fz
  by_cases h : Portals.plane X Y Z
  · obtain ⟨ρ,P,n,lin,x,y,_,b,im,fix,cost⟩ :=
      kernelPair q.ok q.bx tn q.byy.pos un q.byy.lane q.byy.st q.byy.ne
    have w : ρ Z = 0 := by
      rcases h with e|e|e|e <;> rw [e]
      · exact lin.zero
      · exact x
      · exact y
      rw [lin.linear,x,y];rfl
    exact closed q.ok lin b im fix (all _ lin x y w) (by omega)
  have dx : X ≠ Z := fun e => h (.inr (.inl e.symm))
  have dy : Y ≠ Z := fun e => h (.inr (.inr (.inl e.symm)))
  by_cases tu : t = u
  · subst u
    by_cases tv : t = v
    · subst v
      obtain ⟨P,b,c⟩ := allOnOneSpan q.ok ⟨q.fx,q.fy,fz,d,h⟩ q.bx.pos tn q.bx.lane
        q.byy.lane lz all (bandReaders q.ok q.bx)
      exact ⟨P,b,by omega⟩
    exact packTwo q.ok q.bx.pos vs tv tn vn q.bx.lane q.byy.lane lz q.bx.st q.byy.st z
      q.bx.ne q.byy.ne fz.1 d all save
  by_cases tv : t = v
  · subst v
    exact packTwo q.ok q.bx.pos q.byy.pos tu tn un q.bx.lane lz q.byy.lane q.bx.st z q.byy.st
      q.bx.ne fz.1 q.byy.ne dx (fun _ l x z y => all _ l x y z) (fun _ x z y => save _ x y z)
  by_cases uv : u = v
  · subst v
    exact packTwo q.ok q.byy.pos q.bx.pos (Ne.symm tu) un tn q.byy.lane lz q.bx.lane
      q.byy.st z q.bx.st q.byy.ne fz.1 q.bx.ne dy
      (fun _ l y z x => all _ l x y z) (fun _ y z x => save _ x y z)
  have roster : Drop.Roster F [(t,X),(u,Y),(v,Z)] := by
    refine ⟨by simp [tu,tv,uv],?_⟩
    intro w m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨q.bx.pos,tn,q.bx.lane,q.bx.st,q.bx.ne⟩
    · exact ⟨q.byy.pos,un,q.byy.lane,q.byy.st,q.byy.ne⟩
    exact ⟨vs,vn,lz,z,fz.1⟩
  obtain ⟨ρ,b,zero⟩ := roster.batch q.ok
  obtain ⟨P,bb,im,fix,cost⟩ := b.ready q.ok
  have x := zero (t,X) (by simp)
  have y := zero (u,Y) (by simp)
  have w := zero (v,Z) (by simp)
  have credit := q.four d b.lin x y
  exact closed q.ok b.lin bb im fix (all _ b.lin x y w) (by simp only [List.length_cons,List.length_nil];omega)

theorem uniformOrd (tn : t ≠ 7) (un : u ≠ 7) (bz : Uniform F k v Z) : v = 7 := by
  apply Classical.byContradiction;intro vn
  obtain ⟨rank,_,slots⟩ := q.uniformRank bz
  apply q.ordinaryTriple tn un vn rank.2.2.2.1 bz.pos bz.lane rank.2.2.1
  intro ρ _ x y z j a m
  rcases slots _ _ m with e|e|e <;> rw [e] <;> assumption
end Frame
end
end MC.Cut.Strip.Fold.Triad.Three95
