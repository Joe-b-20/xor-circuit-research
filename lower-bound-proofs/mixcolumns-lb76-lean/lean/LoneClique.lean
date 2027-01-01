import PayTriangle
import FullTable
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
variable {M : Mask} {a b c f : Gate}

theorem surpInfo (h : a ∈ surplus F B M L) : a ∈ carriers F B M ∧ a ∉ L := by
  obtain ⟨m,i⟩ := List.mem_filter.mp h
  exact ⟨m,of_decide_eq_true i⟩

/-- Every basis label present in one single-surplus payment must
    appear in every other single-surplus payment. -/
theorem loneShare (p : Valid F) (w : Window B M)
    (basis : (sums (L.map (ext M))).Nodup) (full : FullTable F B M L)
    (ma : a ∈ surplus F B M L) (mb : b ∈ surplus F B M L) (ne : a ≠ b)
    (q : Pays F B M g) (u : LoneLabel F B M L g a)
    (r : Pays F B M h) (v : LoneLabel F B M L h b)
    (mc : c ∈ carriers F B M) (lc : c ∈ L) (e : val c ∈ eqn g) :
    val c ∈ eqn h := by
  obtain ⟨i,t,x,y,o⟩ := full.pair a ma b mb ne
  have gi : g ≠ i := by
    intro z
    subst i
    exact ne ((u.2 b (surpInfo mb).1 y).resolve_left (surpInfo mb).2).symm
  have n : val c ∉ eqn i := by
    intro m
    have eq := onlyCommon p q t gi mc (surpInfo ma).1 e m u.1 x
    exact (surpInfo ma).2 (eq ▸ lc)
  apply Classical.byContradiction
  intro no
  have eb : ext M b ∈ sums (without M L c) := by
    apply r.pivot p w v.1
    intro j mj jh d
    exact otherLabel ((v.2 j mj jh).resolve_right d) (fun z => no (z ▸ jh))
  have ea : ext M a ∈ sums (without M L c) := by
    apply t.pivot p w x
    intro j mj jh d
    rcases o j mj jh with m|z|z
    · exact otherLabel m (fun f => n (f ▸ jh))
    · contradiction
    rw [z];exact eb
  apply absentLabel basis lc
  apply q.pivot p w e
  intro j mj jh d
  rcases u.2 j mj jh with m|z
  · exact otherLabel m d
  rw [z];exact ea

theorem loneExtras (p : Valid F) (w : Window B M)
    (_ma : a ∈ surplus F B M L) (q : Pays F B M g) (u : LoneLabel F B M L g a) :
    ∃ c ∈ carriers F B M, c ∈ L ∧ val c ∈ eqn g := by
  obtain ⟨i,m,j,n,r⟩ := paymentPair p w q.mem q.acrossCut q.changed q.result
  obtain ⟨d,v,t⟩ := of_decide_eq_true r
  by_cases z : i = a
  · exact ⟨j,n,(u.2 j n t).resolve_right (fun k => d (z.trans k.symm)),t⟩
  exact ⟨i,m,(u.2 i m v).resolve_right z,v⟩

theorem loneClique (p : Valid F) (w : Window B M)
    (basis : (sums (L.map (ext M))).Nodup) (full : FullTable F B M L)
    (n : 2 ≤ (surplus F B M L).length) :
    ∃ c ∈ carriers F B M, c ∈ L ∧
      ∀ a ∈ surplus F B M L, ∀ g, Pays F B M g → LoneLabel F B M L g a →
        val c ∈ eqn g ∧ Linked F M c a ∧
        ∀ j ∈ carriers F B M, val j ∈ eqn g → j = c ∨ j = a := by
  have dn : (surplus F B M L).Nodup := ((gatesND p.fr).filter _).filter _
  obtain ⟨b,mb⟩ := List.exists_mem_of_length_pos (show 0 < (surplus F B M L).length by omega)
  obtain ⟨h,r,v⟩ := full.lone b mb
  obtain ⟨c,mc,lc,eh⟩ := loneExtras p w mb r v
  have share (a) (ma : a ∈ surplus F B M L) (g) (q : Pays F B M g)
      (u : LoneLabel F B M L g a) : val c ∈ eqn g := by
    by_cases d : a = b
    · subst a;rw [loneUnique p w basis q r u v];exact eh
    exact loneShare p w basis full mb ma (Ne.symm d) r v q u mc lc eh
  refine ⟨c,mc,lc,?_⟩
  intro a ma g q u
  have cg := share a ma g q u
  have other : ∃ j ∈ surplus F B M L, a ≠ j := by
    apply Classical.byContradiction;intro no
    have d : (surplus F B M L).length ≤ 1 := by
      apply subLen (ys:=[a]) dn
      intro j mj;exact List.mem_singleton.mpr
        (Classical.byContradiction fun e => no ⟨j,mj,Ne.symm e⟩)
    omega
  obtain ⟨d,md,ad⟩ := other
  obtain ⟨f,t,i⟩ := full.lone d md
  have gf : g ≠ f := by
    intro e;subst f
    exact ad ((u.2 d (surpInfo md).1 i.1).resolve_left (surpInfo md).2).symm
  have only (j) (mj : j ∈ carriers F B M) (e : val j ∈ eqn g) : j = c ∨ j = a := by
    rcases u.2 j mj e with lj|z
    · exact .inl (onlyCommon p q t gf mj mc e
        (loneShare p w basis full ma md ad q u t i mj lj e) cg (share d md f t i))
    exact .inr z
  exact ⟨cg,twoLinked p w q mc (surpInfo ma).1 (fun z => (surpInfo ma).2 (z ▸ lc)) cg u.1 only,only⟩

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
