import Complete95
namespace MC.Cut.Strip.Fold.Triad.Three95
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
structure Frame (F : List Gate) (r s k t u : Nat) (X Y : Mask) : Prop where
  ok : Valid F
  small : F.length ≤ 76
  rich : Rich F
  rs : r ≠ s
  rk : r ≠ k
  sk : s ≠ k
  mr : r ∈ affected F
  ms : s ∈ affected F
  branch : k ∈ branchBlocks F
  bx : Fold.Band F r t X
  byy : Fold.Band F s u Y
  nx : ¬Forked F r
  ny : ¬Forked F s
  light : Drop.Light F k
  cover : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s ∨ j = k

theorem extract (p : Valid F) (l : F.length ≤ 76) (z : At95 F) :
    ∃ r s k t u X Y, Frame F r s k t u X Y := by
  obtain ⟨n,m,rich,_,sat,_⟩ := z
  have lone : ∃ k, branchBlocks F = [k] := by
    match h : branchBlocks F with
    | [k] => exact ⟨_,rfl⟩
    | [] | _::_::_ => simp [h] at m
  obtain ⟨k,ek⟩ := lone
  have branch : k ∈ branchBlocks F := by simp [ek]
  have ka := (List.mem_filter.mp branch).1
  have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
  have two : ∃ r s, r ∈ affected F ∧ s ∈ affected F ∧ r ≠ s ∧ r ≠ k ∧ s ≠ k ∧
      ∀ j ∈ affected F, j = r ∨ j = s ∨ j = k := by
    match h : affected F with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [h] at n
    | [a,b,c] =>
      simp [h] at ka nd
      rcases ka with rfl|rfl|rfl
      · exact ⟨b,c,by simp,by simp,nd.2,Ne.symm nd.1.1,Ne.symm nd.1.2,by simp⟩
      · exact ⟨a,c,by simp,by simp,nd.1.2,nd.1.1,Ne.symm nd.2,by simp⟩
      exact ⟨a,b,by simp,by simp,nd.1.1,nd.1.2,nd.2,by simp⟩
  obtain ⟨r,s,mr,ms,rs,rk,sk,cov⟩ := two
  have plain (j) (m : j ∈ affected F) (ne : j ≠ k) :
      ∃ t X, Fold.Band F j t X ∧ ¬Forked F j := by
    have no : ¬(¬Single F (atBlock j) ∨ Forked F j) := by
      intro v
      have g : j ∈ branchBlocks F := List.mem_filter.mpr ⟨m,decide_eq_true v⟩
      exact ne (by simpa [ek] using g)
    obtain ⟨_,d,X,mx,nx,w⟩ := Fold.straightOf p j no
    obtain ⟨t,a,b⟩ := laneStage p mx nx
    exact ⟨t,X,⟨a,b,mx,nx,d,w⟩,fun h => no (.inr h)⟩
  obtain ⟨t,X,bx,nx⟩ := plain r mr rk
  obtain ⟨u,Y,byy,ny⟩ := plain s ms sk
  exact ⟨r,s,k,t,u,X,Y,p,l,rich,rs,rk,sk,mr,ms,branch,bx,byy,nx,ny,sat.2.2 _ ka,
    fun _ _ ma => cov _ (historical.affectedOf p ma)⟩

theorem bandForeign (p : Valid F) (bx : Fold.Band F r t X) : Foreign F X := by
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by rw [bx.count];decide)
  have e := bx.imports _ m
  exact e ▸ RankEdit.Pair.stageForeign p m (e.symm ▸ bx.st)

theorem noCheap (l : F.length ≤ 76) (q : Charge F 11) : False := by
  obtain ⟨P,ok,c⟩ := q
  have := Bundle.cost88 ok;omega

namespace Frame
variable (q : Frame F r s k t u X Y)
include q

theorem swap : Frame F s r k u t Y X :=
  ⟨q.ok,q.small,q.rich,q.rs.symm,q.sk,q.rk,q.ms,q.mr,q.branch,q.byy,q.bx,q.ny,q.nx,q.light,
    fun j a m => by rcases q.cover j a m with e|e|e <;> simp [e]⟩

theorem rank : Independent3 F := RankEdit.Pair.rank77 q.ok (by have := q.small;omega)
theorem present : ∃ a, a ∈ arrivals F k := Bridge.entryAt q.ok (List.mem_filter.mp q.branch).1
theorem fx : Foreign F X := bandForeign q.ok q.bx
theorem fy : Foreign F Y := bandForeign q.ok q.byy
theorem four (e : X ≠ Y) (lin : Lin ρ) (x : ρ X = 0) (y : ρ Y = 0) :
    4 ≤ (F.filter (freeMap F ρ)).length :=
  Drop.fourEither q.ok q.fx q.fy e (bandReaders q.ok q.bx) (bandReaders q.ok q.byy) lin x y

theorem foreignCases (z) (fz : Foreign F z) : z = X ∨ z = Y ∨
    ∃ a ∈ arrivals F k, rawIn F a.1 a.2.1 = z ∨ rawIn F a.1 a.2.2 = z := by
  obtain ⟨n,j,a,m,h⟩ := fz
  rcases q.cover j a m with e|e|e
  · have r := q.bx.imports _ (e ▸ m)
    exact .inl ((RankEdit.Pair.stageArm q.ok m (r.symm ▸ q.bx.st) n h).trans r)
  · have r := q.byy.imports _ (e ▸ m)
    exact .inr (.inl ((RankEdit.Pair.stageArm q.ok m (r.symm ▸ q.byy.st) n h).trans r))
  exact .inr (.inr ⟨a,e ▸ m,h⟩)

theorem pureCases (st : ∀ a ∈ arrivals F k, signal F a ∈ stage F) (z) (fz : Foreign F z) :
    z = X ∨ z = Y ∨ ∃ a ∈ arrivals F k, z = signal F a := by
  rcases q.foreignCases _ fz with e|e|⟨a,m,h⟩
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr ⟨_,m,RankEdit.Pair.stageArm q.ok m (st _ m) fz.1 h⟩)

theorem vanish (x : ρ X = 0) (y : ρ Y = 0) (z : ∀ a ∈ arrivals F k, ρ (signal F a) = 0) :
    ∀ j, ∀ a ∈ arrivals F j, ρ (signal F a) = 0 := by
  intro j a m
  rcases q.cover j a m with e|e|e
  · rw [q.bx.imports _ (e ▸ m),x]
  · rw [q.byy.imports _ (e ▸ m),y]
  exact z _ (e ▸ m)

theorem uniformRank (bz : Uniform F k v Z) :
    RankEdit.Pair.three F X Y Z ∧ (∀ z, Foreign F z → z = X ∨ z = Y ∨ z = Z) ∧
    (∀ j, ∀ a ∈ arrivals F j, signal F a = X ∨ signal F a = Y ∨ signal F a = Z) := by
  have st (a) (m : a ∈ arrivals F k) : signal F a ∈ stage F := by rw [bz.imports a m];exact bz.st
  obtain ⟨a,ma⟩ := q.present
  have fz : Foreign F Z := (bz.imports _ ma) ▸ RankEdit.Pair.stageForeign q.ok ma (st _ ma)
  have all (z) (f : Foreign F z) : z = X ∨ z = Y ∨ z = Z := by
    rcases q.pureCases st _ f with e|e|⟨d,m,h⟩
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr (h.trans (bz.imports _ m)))
  refine ⟨⟨q.fx,q.fy,fz,RankEdit.Pair.force q.rank (fun x h => by
    rcases all x h with e|e|e <;> simp [e])⟩,all,?_⟩
  intro j d m
  rcases q.cover _ _ m with e|e|e
  · exact .inl (q.bx.imports _ (e ▸ m))
  · exact .inr (.inl (q.byy.imports _ (e ▸ m)))
  exact .inr (.inr (bz.imports _ (e ▸ m)))
end Frame
end
end MC.Cut.Strip.Fold.Triad.Three95
