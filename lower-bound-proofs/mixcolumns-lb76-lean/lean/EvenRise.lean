import FixedLowSix
import MixedFive
import EvenLiftSide
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd parity)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x : Mask}

/-- At equality the shortened projection must retain every distinct key.
The extra key x is charged explicitly if it is missing from this list. -/
theorem coverAt33 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F) :
    ∃ G, Valid G ∧ (G.filter charged).length = 33 ∧
      (G.filter Triple.helper).length ≤ (F.filter Triple.helper).length ∧
      ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key) ∧
      ∀ x ∈ wires F, ¬quiet x → key x ∈ wires G := by
  have run0 : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨H,h,c,_,s⟩ := Core.assembleSub run0 (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  obtain ⟨G,v,r,t⟩ := sub (show Valid H from ⟨h,c⟩)
  let Y := inputs.filter (fun x => !Triple.quiet x)
  have eq : Y.map key = Y := by native_decide
  let L := (G.filter charged).map val ++ Y
  have nd : L.Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (wiresND v.fr)
  have incl : L ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append (t.trans (((s.filter charged).map val).map key)) (List.Sublist.refl Y)).subset
  have q := countExcess nd incl
  have f := charge33 v.ok
  have len : (base F).length = (F.filter charged).length + Y.length := by
    unfold base charged Y
    simp only [List.length_append,List.length_map]
  have num : L.length = (G.filter charged).length + Y.length := by
    unfold L;rw [List.length_append,List.length_map]
  unfold over at cap
  refine ⟨G,v,by omega,Nat.le_trans r (s.filter _).length_le,t.trans (((s.filter charged).map val).map key),?_⟩
  intro x m z
  have subL : L ⊆ wires G :=
    (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist).subset
  apply subL
  apply Classical.byContradiction;intro miss
  have ext := countExcess (List.nodup_cons.mpr ⟨miss,nd⟩)
    (List.cons_subset.mpr ⟨rootOfVisible ok m z,incl⟩)
  rw [List.length_cons] at ext
  omega

theorem evenPrice (p : Valid F) (m : x ∈ wires F) (a : ¬act x)
    (n : nib 7 x ≠ 0) (e : odd x = false) : 34 ≤ (F.filter charged).length := by
  apply Nat.le_of_not_gt;intro l
  have small : (F.filter charged).length ≤ 33 := by omega
  have cap : (F.filter charged).length ≤ over F + 33 := by omega
  have d : 5 ≤ (F.filter Seventh.highOnly).length := by
    apply Nat.le_of_not_gt;intro low
    exact n (TwoGap.Shear.noEven p (by omega) m (by simpa using a) e)
  have := live28 p small
  have := split_charge F
  have := Triple.extraCost F
  have := Triple.sixteen p
  obtain ⟨u,off⟩ := singleOffset p (by omega)
  have pure := TwoGap.Shear.fixedLowNoMix p (by omega) off (sameMixedAt33 p.ok cap m a n e)
  have zero : (TwoGap.M F 0 3).length = 0 := by
    apply List.length_eq_zero_iff.mpr;apply List.filter_eq_nil_iff.mpr
    intro g w
    by_cases v : nib 0 (val g) = 0
    · simp [v]
    have s := pure _ (tailVal (List.mem_map_of_mem w)) v
    simp [s]
  have := TwoGap.Shear.isolatedFourteenEven p (by omega) e (sameEvenAt33 p.ok cap m a n e) zero
  omega

/-- Even one nonzero inactive key of even high parity costs a further
    distinct charged value. This applies to the submitted gate list. -/
theorem anyEven34 (ok : Computes F) {x : Mask} (m : x ∈ wires F) (a : ¬act x)
    (n : nib 7 x ≠ 0) (e : odd x = false) : 34 + over F ≤ (F.filter charged).length := by
  apply Nat.le_of_not_gt;intro l
  obtain ⟨G,p,z,_,_,w⟩ := coverAt33 ok (by omega)
  have vis : ¬quiet x := by
    intro q
    apply n
    rw [←(TwoGap.Shear.keyNibs x).2.2,(keyZero x).mp q]
    rfl
  have := evenPrice p (w _ m vis) (by rwa [actKey])
    (by rwa [(TwoGap.Shear.keyNibs x).2.2]) (by rwa [oddKey])
  omega

theorem releases33 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F) :
    HighReleases F := by
  have odds (x : Mask) (m : x ∈ wires F) (a : ¬act x) (n : nib 7 x ≠ 0) : odd x := by
    cases e : odd x
    · have := anyEven34 ok m a n e;omega
    rfl
  intro z hz
  have tab : ([14,13,11,7] : List Nib) ⊆ (primary (col 7)).map (nib 7) := by native_decide
  obtain ⟨x,m,e⟩ := List.mem_map.mp (tab hz)
  have off : ¬act x := of_decide_eq_true (List.all_eq_true.mp
    (show (primary (col 7)).all (fun y => decide (¬act y)) by native_decide) x m)
  let Q := ∃ g ∈ F, usedAt F 7 (val g) ∧ ¬act (val g) ∧ act g.1 ∧ act g.2 ∧ nib 7 (val g) = z
  suffices path F 7 x → ¬act x → nib 7 x = z → Q from this ⟨x,m,.here⟩ off e
  apply ancestors (P:=fun y => path F 7 y → ¬act y → nib 7 y = z → Q)
    ok.1 _ _ (ok.2 _ (RankEdit.over 7 (by decide) m))
  · intro y h _ _ _ u
    have a := List.all_eq_true.mp (show inputs.all (fun t =>
        !([14,13,11,7] : List Nib).contains (nib 7 t)) by native_decide) _ h
    simp [u] at a; simp at hz; grind
  intro g mg l r a t n
  have h : act g.1 = act g.2 := by
    unfold act at t ⊢
    unfold val at t
    bv_decide
  by_cases b : act g.1
  · exact ⟨g,mg,decide_eq_true (.inl a),t,b,h ▸ b,n⟩
  have d : ¬act g.2 := by rwa [←h]
  have eq : nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 := nibXor _ _ _
  by_cases u : nib 7 g.1 = 0
  · exact r (pathParent mg (.inr rfl) a) d (by bv_decide)
  by_cases v : nib 7 g.2 = 0
  · exact l (pathParent mg (.inl rfl) a) b (by bv_decide)
  have j := odds _ (allWires ok.1 mg (by simp [eqn] : g.1 ∈ eqn g)) b u
  have k := odds _ (allWires ok.1 mg (by simp [eqn] : g.2 ∈ eqn g)) d v
  have q : parity z := (show ∀ y ∈ ([14,13,11,7] : List Nib), parity y by decide) z hz
  unfold odd at j k
  unfold TwoGap.Shear.parity at j k q
  exfalso
  bv_decide

theorem branchAt33 (p : Valid F) (cap : (F.filter charged).length ≤ 33 + over F) :
    7 ∈ branchBlocks F := by
  have m : 7 ∈ affected F := by
    apply Classical.byContradiction;intro b
    have c : Clean F [7] := cleanOf F (by decide) (List.Subset.refl _) (by simpa using b)
    have := cleanSeven34 p c
    omega
  apply Classical.byContradiction;intro no
  obtain ⟨d,e⟩ := QuietRoutes.uniqueByMask2567 p 7 (by decide) m no (stripe 0 ||| stripe 3)
    (by decide) (by native_decide)
  have each (z : Nib) (k : z ∈ ([14,13,11,7] : List Nib)) : nib 7 (val d) = z := by
    obtain ⟨g,u,t,v,a,_,b⟩ := releases33 p.ok cap z k
    have f := (e g u t (by simpa [act] using v) (.inl (bne_iff_ne.mp a))).1
    rwa [←f]
  have q := (each 14 (by decide)).symm.trans (each 13 (by decide))
  exact (by decide : (14 : Nib) ≠ 13) q

end
end MC.Cut.Strip.Fold.Triad.Exterior

