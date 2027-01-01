import PortalFinal
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
open Drop

set_option synthInstance.maxSize 4096
local instance (s u v : Nat) : Decidable (options s u v) := by unfold options; infer_instance

theorem visibleShared : ∀ i ∈ positions, ∀ u ∈ positions, ∀ v ∈ positions,
    options (block i) u v → Portals.view i (shared (block i) u v) := by native_decide

/-- Projecting a pure import shared by both blocks leaves only one mixed
residue, so ordinary mixed-block trimming applies. -/
theorem noRepeat (p : Valid F) (l : F.length ≤ 77) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (pair : arrivals F s = [a,d] ∨ arrivals F s = [d,a])
    (eq : signal F a = Y ^^^ Z) (us : u ∈ positions) (vs : v ∈ positions)
    (uv : u ≠ v) (ly : localTo u Y) (lz : localTo v Z)
    (ny : ¬Portals.plane X (signal F d) Y) (nz : ¬Portals.plane X (signal F d) Z)
    (out : ¬Portals.plane X (signal F d) (Y ^^^ Z)) (op : options s u v) :
    X ≠ signal F d := by
  intro xd
  have md : d ∈ arrivals F s := by rcases pair with h|h <;> simp [h]
  have ds := (List.mem_filter.mp (arrival.mp md).2.1).1
  have db := (arrival.mp md).2.2.1
  have ne : shared s u v ≠ t := by
    intro e
    have view := visibleShared _ ds _ us _ vs (db.symm ▸ op)
    rw [db,e] at view
    have hidden := Harbor.hidden p md
    rw [←xd,viewLaw ds bx.pos bx.lane,if_pos view] at hidden
    exact bx.ne hidden
  let k := shared s u v
  have ks := keyIn s u v
  obtain ⟨f,dotx,P,b,tx,ims,global,cost⟩ := five p bx.pos bx.lane bx.st bx.ne
  let ρ := project t X f
  have lin : Lin ρ := linearProj bx.pos bx.lane f
  have kill : ρ X = 0 := by simp [ρ,project,dotx]
  have pr := price t bx.pos tn (nib t X) f global
  rw [spreadEq bx.pos bx.lane] at pr
  change bill ρ ≤ 5 at pr
  have delta : Delta P ρ := by
    intro x;unfold ρ project;split
    · rw [show x ^^^ X ^^^ x = X by bv_decide];exact tx
    rw [show x ^^^ x = 0 by bv_decide];exact List.mem_cons_self
  have ker (x) (n : ¬Portals.plane X (signal F d) x) : ρ x ≠ 0 := by
    unfold Portals.plane at n;unfold ρ project;split <;> bv_decide
  have diff : ρ Y ≠ ρ Z := by have h := ker _ out;rw [lin.linear] at h;bv_decide
  have data : Gap F s u v Y Z ρ := by
    refine ⟨p,lin,us,vs,uv,ly,lz,ker _ ny,ker _ nz,diff,?_,?_⟩
    · intro x m
      have h : x = a ∨ x = d := by rcases pair with e|e <;> simpa [e,or_comm] using m
      rcases h with rfl|rfl
      · exact .inr (by rw [eq,lin.linear])
      exact .inl (by rw [←xd,kill])
    intro j e z m
    rw [bx.imports z (((cov _ _ m).resolve_right e) ▸ m),kill]
  have al := data.aligned
  have full : ∀ j ∈ positions, block j ≠ s → ∀ x ∈ wires F, x ∉ stage F →
      usedAt F j x → seeAt j (ρ x) = ρ x :=
    fun _ pos e _ m n ux => lin.fit p (data.outside _ e) pos rfl m n ux
  have q : Setting F ρ s k := ⟨p,lin,al,ks,
    fun _ m d _ a => (privateMix p lin al ks full m d).2 _ a.1 a.2.1⟩
  have edge : Edge F ρ s k P := by
    intro g mg ng i h x side n w neq
    obtain ⟨m,m'⟩ := parents p mg
    obtain ⟨z,z'⟩ := p.closed _ mg _ h.1 h.2.1
    have mx : x ∈ wires F := by rcases side with rfl|rfl <;> assumption
    have ux : usedAt F i x := by rcases side with rfl|rfl <;> assumption
    have eq : block i = s := Classical.byContradiction fun no => neq (full _ h.1 no x mx n ux)
    have m1 : splitUse F s ρ (seeAt i (ρ x)) := ⟨_,h.1,eq,_,mx,n,ux,w,neq,rfl⟩
    by_cases e : seeAt i (ρ x) ∈ top P
    · exact .inl e
    exact .inr ⟨eq,(data.cross m1
      (fun v => e (v.symm ▸ (show (0:Mask) ∈ top P from List.mem_cons_self)))).2⟩
  have credit : 2 ≤ (F.filter (freeMap F ρ)).length := by
    obtain ⟨g,h,gh,m,n⟩ := bandReaders p bx
    exact subLen (show [g,h].Nodup by simp [gh])
      (show [g,h] ⊆ F.filter (freeMap F ρ) by simp [ReaderCount.member m kill,ReaderCount.member n kill])
  by_cases small : (mix F ρ s k).length ≤ 5
  · obtain ⟨A,one⟩ := exception op rfl bx.pos ne bx.lane f
    obtain ⟨Q,w,inc,ax,cover,amt⟩ := buyMixAny (s:=s) (k:=k) p lin al ks b A
    have exc : Exceptions Q ρ s k := by
      intro i u e x m lc
      have eq : ρ x = A := one i u e x m lc
      rw [eq];exact ax (eq ▸ lc)
    obtain ⟨R,c1,inc1,pay,rate⟩ := q.getPaid w (fun _ m => inc (ims _ m)) (edge.lift inc) cover exc
    obtain ⟨S,ok,c2⟩ := single delta R c1 (List.Subset.trans inc inc1) pay
    have := Bundle.cost88 ok;omega
  obtain ⟨R,c1,inc1,pay,rate⟩ := q.trimCost b ims edge
  obtain ⟨S,c2,inc2,pay2,rate2⟩ := restoreBlock (f:=f) c1 op rfl bx.pos ne bx.lane pay
  obtain ⟨T,ok,c3⟩ := single delta S c2 (List.Subset.trans inc1 inc2) pay2
  have := Bundle.cost88 ok;omega

end
end MC.Cut.Strip.Fold.Triad.PortalFour
