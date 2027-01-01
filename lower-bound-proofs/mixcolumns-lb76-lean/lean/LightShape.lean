import LightDemand
namespace MC.Cut.Strip.Fold.Triad.Three95
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- In the ordinary case, the branch contributes either two more foreign
operands or a dependent triple on one stripe. The former requires four
distinct projected values at the overlap. -/
def Tail (F : List Gate) (k : Nat) (X Y : Mask) :=
  ∃ v w Z W, Pair F k v w Z W ∧ v ≠ 7 ∧ w ≠ 7 ∧ Four X Y Z W ∧
    ((Bridge.DoubleEntry F k ∧ v ≠ w ∧ (∀ a ∈ arrivals F k, signal F a = Z ^^^ W) ∧
       (∀ z, Foreign F z → z = X ∨ z = Y ∨ z = Z ∨ z = W) ∧ Busy F k v w X Y) ∨
     (Bridge.Triangle F k ∧ v = w ∧ Foreign F (Z ^^^ W) ∧
       (∀ z, Foreign F z → z = X ∨ z = Y ∨ z = Z ∨ z = W ∨ z = Z ^^^ W)))

namespace Frame
variable (q : Frame F r s k t u X Y)
include q

theorem triangleShape (tn : t ≠ 7) (un : u ≠ 7) (ord : ¬UsesSeven F) (tr : Bridge.Triangle F k) :
    Tail F k X Y := by
  have orig := tr
  obtain ⟨st,⟨v,vs,loc⟩,_,a,d,o,h,sum⟩ := tr
  have ha : a ∈ arrivals F k := by simp [h]
  have hd : d ∈ arrivals F k := by simp [h]
  have ho : o ∈ arrivals F k := by simp [h]
  have f (z) (m : z ∈ arrivals F k) := RankEdit.Pair.stageForeign q.ok m (st _ m)
  have vn : v ≠ 7 := fun e => ord ⟨_,f _ ha,e ▸ loc _ ha⟩
  have so : signal F o = signal F a ^^^ signal F d := by bv_decide
  have pair : Pair F k v v (signal F a) (signal F d) := by
    refine ⟨f _ ha,f _ hd,vs,vs,loc _ ha,loc _ hd,?_⟩
    intro z m
    simp [h] at m
    rcases m with rfl|rfl|rfl <;> simp [Portals.plane,so]
  have fw : Foreign F (signal F a ^^^ signal F d) := so ▸ f _ ho
  have xy := q.triangleNe tn vn pair fw st
  refine ⟨v,v,_,_,pair,vn,vn,q.pairRank tn un vn vn xy pair,.inr ⟨orig,rfl,fw,?_⟩⟩
  intro z m
  rcases q.pureCases st z m with e|e|⟨b,n,g⟩
  · exact .inl e
  · exact .inr (.inl e)
  rw [g];exact .inr (.inr ((pair.imports _ n).resolve_left (arrival.mp n).2.2.2))

theorem doubleShape (tn : t ≠ 7) (un : u ≠ 7) (ord : ¬UsesSeven F) (tr : Bridge.DoubleEntry F k) :
    Tail F k X Y := by
  have orig := tr
  obtain ⟨a,eq,_,m,y,z,_⟩ := tr
  have ma : a ∈ arrivals F k := by simp [eq]
  have ns : signal F a ∉ stage F := by rw [m];exact nonstage (arrival.mp ma).2.1
  obtain ⟨fy,fz⟩ := mixedForeign q.ok ma ns ⟨y,z⟩ m
  obtain ⟨v,vs,ly⟩ := laneStage q.ok y fy.1
  obtain ⟨w,ws,lz⟩ := laneStage q.ok z fz.1
  have vn : v ≠ 7 := fun e => ord ⟨_,fy,e ▸ ly⟩
  have wn : w ≠ 7 := fun e => ord ⟨_,fz,e ▸ lz⟩
  have vw : v ≠ w := by
    intro e;subst w
    exact ns (localStage q.ok ma vs (by rw [m,val];exact (Ripple.oneSpace v).add ly lz))
  have cov (b) (mb : b ∈ arrivals F k) : signal F b = a.2.1 ^^^ a.2.2 := by
    simp [eq] at mb;subst b;exact m
  have pair : Pair F k v w a.2.1 a.2.2 :=
    ⟨fy,fz,vs,ws,ly,lz,fun _ mb => .inr (.inr (.inr (cov _ mb)))⟩
  have all (x) (u : Foreign F x) : x = X ∨ x = Y ∨ x = a.2.1 ∨ x = a.2.2 := by
    rcases q.foreignCases x u with e|e|⟨b,n,g⟩
    · exact .inl e
    · exact .inr (.inl e)
    simp [eq] at n;subst b
    have r := (List.mem_filter.mp (arrival.mp ma).2.1).1
    have ne := u.1
    rcases rawCases q.ok r a.2.1 with h|⟨_,h⟩ <;>
      rcases rawCases q.ok r a.2.2 with e|⟨_,e⟩ <;> bv_decide
  have xy := q.mixedNe tn pair vw cov all
  have ind := q.pairRank tn un vn wn xy pair
  exact ⟨v,w,_,_,pair,vn,wn,ind,.inl ⟨orig,vw,cov,all,q.mixedDemand tn un pair vw ind cov⟩⟩

theorem normal (ord : ¬UsesSeven F) : t ≠ 7 ∧ u ≠ 7 ∧ Tail F k X Y := by
  have tn : t ≠ 7 := fun e => ord ⟨_,q.fx,e ▸ q.bx.lane⟩
  have un : u ≠ 7 := fun e => ord ⟨_,q.fy,e ▸ q.byy.lane⟩
  refine ⟨tn,un,?_⟩
  rcases q.light with h|⟨v,Z,b⟩|h
  · exact q.doubleShape tn un ord h
  · have := (q.uniformRank b).1.2.2.1
    exact (ord ⟨Z,this,(q.uniformOrd tn un b) ▸ b.lane⟩).elim
  exact q.triangleShape tn un ord h
end Frame

theorem ordinary95 (p : Valid F) (l : F.length ≤ 76) (z : At95 F) :
    UsesSeven F ∨ ∃ r s k t u X Y, Frame F r s k t u X Y ∧ t ≠ 7 ∧ u ≠ 7 ∧ Tail F k X Y := by
  by_cases ord : UsesSeven F
  · exact .inl ord
  obtain ⟨r,s,k,t,u,X,Y,q⟩ := extract p l z
  exact .inr ⟨_,_,_,_,_,_,_,q,q.normal ord⟩
end
end MC.Cut.Strip.Fold.Triad.Three95
