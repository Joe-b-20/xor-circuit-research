import StraightRank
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

/-- A sole import from stripe seven leaves a plane of ordinary values
too small, including the case when its whole nonzero triangle occurs. -/
theorem planeSeven (p : Routes.Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (bx : Fold.Band F r 7 X) (nf : ¬Forked F r) (rich : Rich F)
    (byy : Fold.Band F s u Y) (bz : Fold.Band F k v Z) (un : u ≠ 7) (vn : v ≠ 7)
    (away : ∀ j, j ≠ r → ∀ a ∈ arrivals F j, Portals.plane Y Z (signal F a)) :
    Charge F 11 := by
  have fy := ind.2.1;have fz := ind.2.2.1
  have yz : Y ≠ Z := fun e => ind.2.2.2.2 (.inr (.inr (.inl e.symm)))
  have ry := bandReaders p byy
  have rz := bandReaders p bz
  have base := ReaderCount.bandDistrict p bx
  have us := byy.pos
  have ly := byy.lane
  have lz := bz.lane
  by_cases uv : u = v
  · subst v
    obtain ⟨P,b,inc,cost⟩ := start p
    have y := inc byy.st
    have z := inc bz.st
    obtain ⟨Q,c,up,su,o⟩ := b.extendBase y z (laneOf us ((Ripple.oneSpace u).add ly lz))
    obtain ⟨ρ,R,q,h,j,e,k,allU,d,t⟩ :=
      injectPair us un ly lz fy.1 fz.1 yz c (up.base y) (up.base z) su
    have w : Triad.Solo F r ρ :=
      ⟨base,nf,q.toLin,fun _ l => q.outside _ (other us bx.pos un l),
        fun _ ne _ ma => gone q.toLin h j (away _ ne _ ma)⟩
    have save := ReaderCount.four p fy fz us ly lz yz ry rz h j
    have sub := inc.trans (up.base.trans k)
    have img : Images F R ρ := by
      intro x mx
      by_cases o : nib u x = 0
      · rw [q.outside _ o];exact sub mx
      have l := (stageInfo p.fr).2.2.1 _ mx _ us o
      exact allU x l
    obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
      rw [bx.count];decide)
    have cheap : Charge F 10 := w.finish (N:=5) e img d m
      (.inr ⟨by decide,Nat.le_of_eq bx.count,sub,rich⟩) (by omega)
    obtain ⟨S,valid,price⟩ := cheap
    exact ⟨S,valid,by omega⟩
  have vs := bz.pos
  obtain ⟨σ,k,z,_⟩ := (Drop.batchNil p).addOne p vs vn (by simp) lz bz.st fz.1
  obtain ⟨ρ,q,h,o⟩ := k.addOne p us un (by simp [uv]) ly byy.st fy.1
  have j : ρ Z = 0 := (o _ vs (Ne.symm uv) _ lz).trans z
  obtain ⟨P,b,im,fix,cost⟩ := q.ready p
  have eq := q.outside 7 bx.pos (by simp [Ne.symm un,Ne.symm vn])
  have w : Triad.Solo F r ρ :=
    ⟨base,nf,q.lin,eq,fun _ ne _ ma => gone q.lin h j (away _ ne _ ma)⟩
  have save := Drop.fourEither p fy fz yz ry rz q.lin h j
  have n := w.q.count nf;rw [bx.count] at n
  have buy : ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (targets F r 7).map ρ ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
    by_cases ne : r = 2
    · exact ReaderCount.price rich q b im n (fun _ m => (w.region m).1 ne)
    have both : Together ((targets F r 7).map ρ) := by
      obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
        rw [bx.count];decide)
      have c := (only7 w.q (List.mem_filter.mp (arrival.mp m).2.1).1 (arrival.mp m).2.2.1).2
      rcases c.resolve_left ne with e|e
      · exact ⟨4,by decide,fun _ m => (w.region m).2.1 e⟩
      exact ⟨6,by decide,fun _ m => (w.region m).2.2 e⟩
    obtain ⟨Q,e,inc,v,t⟩ := keepBoth b (by rw [List.length_map];exact n) both
    exact ⟨Q,e,inc,v,by omega⟩
  obtain ⟨Q,e,inc,v,t⟩ := buy
  have repair : Repair Q ρ 10 := fun R r u => fix R r (inc.trans u)
  exact account p q.lin e (fun _ m => inc (im _ m)) w.same (w.border v) repair (by omega)

end
end MC.Cut.Strip.Fold.Triad.Straight
