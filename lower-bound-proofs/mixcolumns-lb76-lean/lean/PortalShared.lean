import PortalCommon
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
theorem apartMask (ts : t ∈ positions) (us : u ∈ positions) (tu : t ≠ u)
    (lx : localTo t X) (ly : localTo u Y) (hb : Y.getLsbD b) : X.getLsbD b = false := by
  have q := stripeApart ts us tu
  have k : X &&& Y = 0 := by unfold localTo at lx ly;bv_decide
  have r := congrArg (fun x : Mask => x.getLsbD b) k
  simpa [hb] using r

theorem markedSum (p : Valid F) (h : a ∈ arrivals F s) (y : signal F a ∈ stage F)
    (rd : NextReader F X a.2) (hx : X.getLsbD b = false) (hy : (signal F a).getLsbD b) :
    Mark F b a ∧ val a.2 = X ^^^ signal F a := by
  have neq : X ≠ signal F a := by intro r;rw [r,hy] at hx;contradiction
  have sum : val a.2 = X ^^^ signal F a := by
    have u := (readerAt p h y).2.2.1;have v := rd.2.2.1
    unfold readsMask at u v;unfold val;bv_decide
  obtain ⟨mem,use,_,_⟩ := arrival.mp h
  exact ⟨⟨mem,use,((portBit p mem use).mp hy).2.2.1,by simp [sum,hx,hy]⟩,sum⟩

theorem fourOf (m : g ∈ F.filter (freeMap F ρ)) (n : h ∈ F.filter (freeMap F ρ))
    (d : g ≠ h) (z : k ∈ F.filter (freeMap F ρ)) (v : k ∉ [g,h])
    (w : ∃ x ∈ F.filter (freeMap F ρ), x ∉ [g,h,k]) :
    4 ≤ (F.filter (freeMap F ρ)).length := by
  obtain ⟨x,r,s⟩ := w
  have nd : (x::k::[g,h]).Nodup := by simp at v s; simp [d,v,s]
  exact subLen nd (show [x,k,g,h] ⊆ F.filter (freeMap F ρ) by simp [r,m,n,z])

theorem singleOverlap (p : Valid F) (lin : Lin ρ)
    (m : NextReader F X g) (n : NextReader F X h) (d : g ≠ h)
    (mx : X ∈ stage F) (mz : Z ∈ stage F) (lz : NextReader F Z k) (out : k ∉ [g,h])
    (ma : a ∈ arrivals F s) (y : signal F a ∈ stage F)
    (hb : (signal F a).getLsbD b) (hx : X.getLsbD b = false) (hz : Z.getLsbD b = false)
    (x : ρ X = 0) (v : ρ (signal F a) = 0) (z : ρ Z = 0) :
    4 ≤ (F.filter (freeMap F ρ)).length := by
  refine fourOf (ReaderCount.member m x) (ReaderCount.member n x) d (ReaderCount.member lz z) out ?_
  by_cases e : a.2 ∈ [g,h,k]
  · have rd (w) (i : w ∈ [g,h,k]) : ∃ T ∈ stage F, readsMask w T ∧ ρ T = 0 ∧ T.getLsbD b = false := by
      have sta (T) (r : NextReader F T w) (hy : T.getLsbD b = false) (s : ρ T = 0)
          (st : T ∈ stage F) : ∃ t ∈ stage F, readsMask w t ∧ ρ t = 0 ∧ t.getLsbD b = false :=
        ⟨T,st,r.2.2.1,s,hy⟩
      simp at i;rcases i with rfl|rfl|rfl
      · exact sta _ m hx x mx
      · exact sta _ n hx x mx
      exact sta _ lz hz z mz
    have sum (T) (r : NextReader F T a.2) (hy : T.getLsbD b = false) (s : ρ T = 0) :
        Mark F b a ∧ ρ (val a.2) = 0 := by
      obtain ⟨u,eq⟩ := markedSum p ma y r hy hb
      exact ⟨u,by rw [eq,lin.linear,s,v];rfl⟩
    have q : Mark F b a ∧ ρ (val a.2) = 0 := by
      simp at e;rcases e with t|t|t
      · exact sum _ (t.symm ▸ m) hx x
      · exact sum _ (t.symm ▸ n) hx x
      exact sum _ (t.symm ▸ lz) hz z
    exact escape p lin q.1 q.2 rd
  exact ⟨_,ReaderCount.member (readerAt p ma y) v,e⟩

theorem dualOverlap (p : Valid F) (lin : Lin ρ)
    (ma : a ∈ arrivals F s) (md : d ∈ arrivals F s)
    (y : signal F a ∈ stage F) (z : signal F d ∈ stage F)
    (mx : X ∈ stage F) (ra : NextReader F X a.2) (rd : NextReader F X d.2)
    (ha : (signal F a).getLsbD b) (hx : X.getLsbD b = false) (hz : (signal F d).getLsbD b = false)
    (hd : (signal F d).getLsbD i) (hi : X.getLsbD i = false)
    (x : ρ X = 0) (v : ρ (signal F a) = 0) (w : ρ (signal F d) = 0) :
    4 ≤ (F.filter (freeMap F ρ)).length := by
  obtain ⟨ak,asum⟩ := markedSum p ma y ra hx ha
  obtain ⟨dk,dsum⟩ := markedSum p md z rd hi hd
  have ne : signal F a ≠ signal F d := by intro q;rw [q,hz] at ha;contradiction
  have ne' : val a.2 ≠ val d.2 := by bv_decide
  have diff : a.2 ≠ d.2 := fun e => ne' (congrArg val e)
  have ka : ρ (val a.2) = 0 := by rw [asum,lin.linear,x,v];rfl
  have kd : ρ (val d.2) = 0 := by rw [dsum,lin.linear,x,w];rfl
  have basic (o : Spot) (r : NextReader F X o.2) (m : o ∈ arrivals F s)
      (st : signal F o ∈ stage F) (n : X ≠ signal F o) :
      o.2.1 ∈ stage F ∧ o.2.2 ∈ stage F := by
    rcases r.2.2.1 with j|j <;> rcases (readerAt p m st).2.2.1 with k|k
    · exact (n (j.symm.trans k)).elim
    · exact ⟨j.symm ▸ mx,k.symm ▸ st⟩
    · exact ⟨k.symm ▸ st,j.symm ▸ mx⟩
    exact (n (j.symm.trans k)).elim
  have ab := basic a ra ma y (by intro q;rw [q,ha] at hx;contradiction)
  have db := basic d rd md z (by intro q;rw [q,hd] at hi;contradiction)
  have other (k h : Gate) (n : val k ∉ stage F) (c : Child k h) : h ∉ [a.2,d.2] := by
    intro hit
    simp at hit;rcases hit with rfl|rfl <;> rcases c with l|l <;> rw [l] at n <;> simp_all
  obtain ⟨o,og,ou,ow,oc,_⟩ := successor p ak
  obtain ⟨e,eg,eu,ew,ec,_⟩ := successor p dk
  have charge (o : Spot) (m : o.2 ∈ F) (n : val o.2 ∉ stage F) (k : Gate)
      (z : ρ (val k) = 0) (c : Child k o.2) : o.2 ∈ F.filter (freeMap F ρ) := by
    refine List.mem_filter.mpr ⟨m,decide_eq_true ⟨n,?_⟩⟩
    rcases c with v|v
    · exact .inl (v ▸ z)
    exact .inr (.inl (v ▸ z))
  refine fourOf (ReaderCount.member ra x) (ReaderCount.member rd x) diff
    (charge o og (nonstage ou) _ ka oc) (other _ _ ra.2.1 oc) ?_
  by_cases h : e.2 = o.2
  · rw [h] at ec
    have sum : val o.2 = val a.2 ^^^ val d.2 := by
      change val a.2 = o.2.1 ∨ val a.2 = o.2.2 at oc
      change val d.2 = o.2.1 ∨ val d.2 = o.2.2 at ec
      unfold val at *;bv_decide
    have ko : ρ (val o.2) = 0 := by rw [sum,lin.linear,ka,kd];rfl
    have mark : Mark F b o := by
      refine ⟨og,ou,ow,?_⟩
      change (val o.2).getLsbD b
      simp [sum,asum,dsum,hx,hz,ha]
    obtain ⟨r,rg,ru,_,rc,_⟩ := successor p mark
    refine ⟨_,charge r rg (nonstage ru) _ ko rc,?_⟩
    have k := other _ _ (nonstage ou) rc
    have neq : r.2 ≠ o.2 := by
      intro eq;rw [eq] at rc
      have a0 : val a.2 ≠ 0 := fun z => by have := ak.2.2.2;rw [z] at this;simp at this
      have d0 : val d.2 ≠ 0 := fun z => by have := dk.2.2.2;rw [z] at this;simp at this
      change val a.2 = o.2.1 ∨ val a.2 = o.2.2 at oc
      change val d.2 = o.2.1 ∨ val d.2 = o.2.2 at ec
      change val o.2 = o.2.1 ∨ val o.2 = o.2.2 at rc
      bv_decide
    simp at k; simp [k,neq]
  have q := other _ _ rd.2.1 ec
  exact ⟨_,charge e eg (nonstage eu) _ kd ec,by simp at q; simp [q,h]⟩

end
end MC.Cut.Strip.Fold.Triad.PortalFour
