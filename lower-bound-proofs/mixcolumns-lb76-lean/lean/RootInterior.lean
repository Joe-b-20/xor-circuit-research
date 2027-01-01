import TwoRoots
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b c f : Gate}
open Trim

/-- A root of the clique only carries an interior that was already
    present in its ancestry, even when intervening mixed carriers occur. -/
theorem rootInterior (p : Valid F) (w : Window B M) (sub : L ⊆ carriers F B M)
    (link : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Linked F M x y)
    (all : ∀ g, Pays F B M g → ∀ j ∈ carriers F B M, val j ∈ eqn g → j ∈ L)
    (ma : a ∈ L) (ra : ∀ k ∈ L, ¬ Child k a) : Leads F (val a &&& M) (val a) := by
  obtain ⟨m,o,nz,_⟩ := mx (sub ma)
  obtain ⟨_,left,right⟩ := acrossIff.mp o
  let P := fun y => reaches F B y → reaches F (complement B) y →
    y &&& M = val a &&& M → Leads F (val a &&& M) y
  have sc (y) (my : y ∈ stage F) : P y := by
    intro _ _ e
    have h : y &&& M ≠ 0 := fun z => nz (e.symm.trans z)
    have d := (stageProject p w (List.mem_cons_of_mem 0 my)).resolve_left h
    rw [←e,d]
    exact .here
  suffices P (val a) from this left right rfl
  apply ancestors (P:=P) p.ok.1 (fun y u _ => sc y ((stageInfo p.fr).1 u)) _
    (allWires p.ok.1 m (by simp [eqn] : val a ∈ eqn a))
  intro g u ih jh
  by_cases d : val g ∈ stage F
  · exact sc _ d
  intro l r h
  by_cases t : val g &&& M = val g
  · rw [←h,t];exact .here
  by_cases i : g.1 &&& M = 0
  · exact .via (jh (follow u l).2 (follow u r).2 (by unfold val at h ⊢;bv_decide)) u (.inr rfl)
  by_cases j : g.2 &&& M = 0
  · exact .via (ih (follow u l).1 (follow u r).1 (by unfold val at h ⊢;bv_decide)) u (.inl rfl)
  have z : val g &&& M ≠ 0 := fun e => nz (h.symm.trans e)
  have c := acrossIff.mpr ⟨d,l,r⟩
  have b : mustPay M g := decide_eq_true ⟨i,j,by unfold val at t;bv_decide⟩
  have q : Pays F B M g := ⟨u,c,b,z⟩
  have mg := all g q g (mix u c z t) (by simp [eqn])
  have e : g = a := by
    apply Classical.byContradiction;intro ne
    have eq := (link g mg a ma ne).1
    unfold ext at eq
    exact ne (sameGate p.fr m u (by bv_decide))
  subst g
  exfalso
  rcases (of_decide_eq_true b).2.2 with f|f
  · obtain ⟨k,mk,v,_⟩ := mixedParent p w u c (.inl rfl) f i
    exact ra k (all _ q k mk (by simp [eqn,v])) (.inl v)
  obtain ⟨k,mk,v,_⟩ := mixedParent p w u c (.inr rfl) f j
  exact ra k (all _ q k mk (by simp [eqn,v])) (.inr v)

/-- Two roots would feed a single local result which could instead
    be produced from the earlier interior values. -/
theorem noClique (p : Timely F) (w : Window B M) (sub : L ⊆ carriers F B M)
    (n : 3 ≤ L.length) (nd : L.Nodup)
    (link : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Linked F M x y)
    (all : ∀ g, Pays F B M g → ∀ j ∈ carriers F B M, val j ∈ eqn g → j ∈ L) : False := by
  obtain ⟨a,ma,b,mb,ab,ra,rb⟩ := twoRoots (toReduced p) sub n nd link
  obtain ⟨eq,u⟩ := link a ma b mb ab
  obtain ⟨g,m,q⟩ := (u.resolve_left (rb a ma)).resolve_left (ra b mb)
  have x := rootInterior p.valid w sub link all ma ra
  have y := rootInterior p.valid w sub link all mb rb
  have t (z : Gate) (mz : z ∈ L) : val z &&& M ≠ val z := by
    intro e
    exact (mx (sub mz)).2.2.2 (by unfold ext;bv_decide)
  have s := strictStamp p.valid x (t a ma)
  have r := strictStamp p.valid y (t b mb)
  apply noEarlier (h:=(val a &&& M,val b &&& M)) p m
  · change (val a &&& M) ^^^ (val b &&& M) = val g
    rw [q.result]
    unfold ext at eq;bv_decide
  · rcases q with ⟨i,j⟩|⟨i,j⟩
    · exact ⟨.inl (i.symm ▸ x),.inr (j.symm ▸ y)⟩
    exact ⟨.inr (j.symm ▸ x),.inl (i.symm ▸ y)⟩
  change max (stamp F (val a &&& M)) (stamp F (val b &&& M)) < max (stamp F g.1) (stamp F g.2)
  rcases q with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] <;> omega

end Spill
#print axioms Spill.noClique
end
end MC.Cut.Strip.Fold.Triad.Core
