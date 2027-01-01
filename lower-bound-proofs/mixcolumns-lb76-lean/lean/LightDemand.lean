import LightRank
namespace MC.Cut.Strip.Fold.Triad.Three95
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- Each *triple* of values on one stripe costs at most five gates.
A repeated value is covered by keepPair. Of three distinct values, at
least one differs from the all-ones nibble and costs at most two. -/
theorem threeCheap (b : Build [] P) (ks : k ∈ positions) (lx : localTo k x)
    (ly : localTo k y) (lz : localTo k z) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ x ∈ top Q ∧ y ∈ top Q ∧ z ∈ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  have aux {x y z : Mask} (a : localTo k x) (c : localTo k y) (d : localTo k z)
      (e : x ≠ stripe k) :
      ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ x ∈ top Q ∧ y ∈ top Q ∧ z ∈ top Q ∧
        Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
    obtain ⟨R,r,i,h,g,f⟩ := keepPair b ks c d
    obtain ⟨Q,q,u,v,t⟩ := cheap r ks a (fun n => (e n).elim)
    exact ⟨Q,q,i.trans u,v,u h,u g,by omega⟩
  by_cases a : x = stripe k
  · by_cases c : y = stripe k
    · have e : y = x := c.trans a.symm
      obtain ⟨Q,q,i,u,v,t⟩ := keepPair b ks lx lz
      exact ⟨Q,q,i,u,e.symm ▸ u,v,by omega⟩
    obtain ⟨Q,q,i,u,v,r,t⟩ := aux ly lx lz c
    exact ⟨Q,q,i,v,u,r,t⟩
  exact aux lx ly lz a

def Busy (F : List Gate) (k v w : Nat) (X Y : Mask) :=
  options k v w ∧ ∃ ρ : Mask → Mask, Lin ρ ∧ (∀ z, ρ z = 0 ↔ Portals.plane X Y z) ∧
    ∃ L : Word, L.Nodup ∧ L.length = 4 ∧ ∀ h ∈ L, splitUse F k ρ h ∧
      localTo (shared k v w) h ∧ h ∉ (0:Mask)::inputs ∧ ∀ z ∈ stage F, ρ z ≠ h

theorem splitFour {n : Nat} (gap : Gap F k v w Z W ρ)
    (small : F.length ≤ 76) (b : Build [] P) (im : Images F P ρ) (fix : Repair P ρ n)
    (cost : Bundle.totalCost P + n ≤ kept F + 10)
    (save : 4 ≤ (F.filter (freeMap F ρ)).length) :
    options k v w ∧ ∃ L : Word, L.Nodup ∧ L.length = 4 ∧
      ∀ x ∈ L, splitUse F k ρ x ∧ localTo (shared k v w) x ∧ x ∉ top P := by
  obtain ⟨op,L,nd,len,law⟩ := gap.demand small b im fix cost (by omega)
  have e : ∃ x y z, L = [x,y,z] := by
    match h : L with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  obtain ⟨x,y,z,rfl⟩ := e
  have extra : ∃ h, splitUse F k ρ h ∧ h ∉ top P ∧ h ∉ [x,y,z] := by
    apply Classical.byContradiction;intro no
    obtain ⟨Q,q,inc,xx,yy,zz,c⟩ := threeCheap b (keyIn k v w)
      (law x (by simp)).2.1 (law y (by simp)).2.1 (law z (by simp)).2.1
    have border : Border F ρ Q := by
      intro g mg ng i a x1 side nh h neq
      obtain ⟨m,m'⟩ := parents gap.ok mg
      obtain ⟨z1,z'⟩ := gap.ok.closed _ mg _ a.1 a.2.1
      have mx : x1 ∈ wires F := by rcases side with rfl|rfl <;> assumption
      have ux : usedAt F i x1 := by rcases side with rfl|rfl <;> assumption
      have eq : block i = k := by
        apply Classical.byContradiction;intro nk
        exact neq (gap.lin.fit gap.ok (gap.outside _ nk) a.1 rfl mx nh ux)
      have m1 : splitUse F k ρ (seeAt i (ρ x1)) := ⟨_,a.1,eq,_,mx,nh,ux,h,neq,rfl⟩
      apply Classical.byContradiction;intro bad
      have sub : [x,y,z] ⊆ top Q := by simp [xx,yy,zz]
      exact no ⟨_,m1,fun t => bad (inc t),fun t => bad (sub t)⟩
    have rep : Repair Q ρ n := fun R c l => fix R c (inc.trans l)
    exact noCheap small (account (N:=11) gap.ok gap.lin q (fun _ h => inc (im _ h))
      gap.aligned border rep (by omega))
  obtain ⟨h,m,a,j⟩ := extra
  have l := (gap.cross m (fun e => a (e.symm ▸ (show (0:Mask) ∈ top P from List.mem_cons_self)))).2
  refine ⟨op,h::[x,y,z],List.nodup_cons.mpr ⟨j,nd⟩,rfl,?_⟩
  intro u g;rcases List.mem_cons.mp g with rfl|g
  · exact ⟨m,l,a⟩
  exact law _ g

namespace Frame
variable (q : Frame F r s k t u X Y)
include q

theorem mixedDemand (tn : t ≠ 7) (un : u ≠ 7) (p : Pair F k v w Z W)
    (vw : v ≠ w) (ind : Four X Y Z W)
    (cov : ∀ a ∈ arrivals F k, signal F a = Z ^^^ W) : Busy F k v w X Y := by
  obtain ⟨ρ,P,n,lin,x,y,ker,b,im,fix,cost⟩ :=
    kernelPair q.ok q.bx tn q.byy.pos un q.byy.lane q.byy.st q.byy.ne
  have ne : ρ Z ≠ ρ W := by
    intro e;apply ind.2.2.2;apply ker;rw [lin.linear,e];bv_decide
  have gap : Gap F k v w Z W ρ := by
    refine ⟨q.ok,lin,p.vp,p.wp,vw,p.lz,p.lw,fun e => ind.2.1 (ker _ e),
      fun e => ind.2.2.1 (ker _ e),ne,?_,?_⟩
    · intro a m;exact .inr (by rw [cov _ m,lin.linear])
    intro j e a m
    rcases q.cover _ _ m with h|h|h
    · rw [q.bx.imports _ (h ▸ m),x]
    · rw [q.byy.imports _ (h ▸ m),y]
    contradiction
  obtain ⟨op,L,nd,len,c⟩ := splitFour gap q.small b im fix cost (q.four ind.1 lin x y)
  refine ⟨op,ρ,lin,fun _ => ⟨ker _,gone lin x y⟩,L,nd,len,?_⟩
  intro h m
  obtain ⟨use,l,notIn⟩ := c _ m
  exact ⟨use,l,fun t => notIn (inputTop b t),fun z h e => notIn (e ▸ im _ h)⟩
end Frame
end
end MC.Cut.Strip.Fold.Triad.Three95
