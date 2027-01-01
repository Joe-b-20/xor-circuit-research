import ChargeRise
import OneMixedOnly

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act)
open TwoGap.Shear (odd move Conflict)
open TwoGap (M)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y z w e : Mask}

/-- With five high-only gates, only one nonzero even offset is possible. -/
theorem singleOffset (p : Valid F) (d : (F.filter Seventh.highOnly).length ≤ 5) :
    ∃ e : Nib, ∀ x ∈ wires F, act x = false → odd x = false → nib 7 x = 0 ∨ nib 7 x = e := by
  have := TwoGap.Shear.extra p
  have k : (TwoGap.Shear.evens F).length ≤ 1 := by omega
  obtain ⟨e,h⟩ : ∃ e : Nib, TwoGap.Shear.evens F ⊆ [e] := by
    cases t : TwoGap.Shear.evens F with
    | nil => exact ⟨0,List.nil_subset _⟩
    | cons x L =>
      rw [t,List.length_cons] at k
      rw [List.eq_nil_of_length_eq_zero (by omega : L.length = 0)]
      exact ⟨x,List.Subset.refl _⟩
  refine ⟨e,?_⟩
  intro x m u v
  have q := TwoGap.nibClosure (fun _ m => TwoGap.nibIncl (h m)) (TwoGap.Shear.known p m u v)
  exact (show ∀ a b : Nib, b ∈ TwoGap.nibSums [a] → b = 0 ∨ b = a by native_decide) _ _ q

/-- The same uniqueness statement holds before removal of zero and
    duplicate gates, whenever the distinct-key charge is at most 33. -/
theorem sameEvenAt33 (ok : Computes F) (cap : (F.filter charged).length ≤ over F + 33)
    {e : Mask} (me : e ∈ wires F) (ae : ¬act e) (ne : nib 7 e ≠ 0) (oe : odd e = false) :
    ∀ y ∈ wires F, ¬act y → odd y = false → nib 7 y ≠ 0 → nib 7 y = nib 7 e := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,w,fr,_,s,k⟩ := Core.discardZero run
  have keep {x : Mask} (m : x ∈ wires F) (n : x ≠ 0) : x ∈ wires G :=
    k _ (List.mem_append.mpr ((List.mem_append.mp m).imp_right (List.mem_cons_of_mem _))) n
  have p : Valid G := ⟨⟨w,fun x h => keep (ok.2 _ h)
    (fun u => (show (0 : Mask) ∉ outputs by native_decide) (u ▸ h))⟩,fr⟩
  intro y my ay oy ny
  apply Classical.byContradiction;intro bad
  obtain ⟨A,l,t,r,j⟩ := tenHigh p (keep my (fun h => ny (by rw [h];rfl)))
    (keep me (fun h => ne (by rw [h];rfl))) ay ae ny ne oy oe bad
  have := inactive34 p A (by omega) t r j
  have := distinctSub s
  omega

private theorem roomAt33 (ok : Computes F) (cap : (F.filter charged).length ≤ over F + 33)
    (me : e ∈ wires F) (ae : ¬act e) (ne : nib 7 e ≠ 0) (oe : odd e = false)
    (V : Word) (n : V.Nodup) (s : V ⊆ (base F).map key) (a : ∀ x ∈ V, act x) :
    V.length ≤ 36 := by
  let S : Word := [MC.unit 7,MC.unit 15,MC.unit 23,MC.unit 31,row 7,row 15,row 23,row 31]
  have check : S.all (fun w => decide ((w ∈ inputs ∨ w ∈ outputs) ∧ ¬act w ∧
      odd w ∧ ¬Triple.quiet w)) := by unfold S;native_decide
  have table (y : Mask) (m : y ∈ S.map key) :
      y ∈ (base F).map key ∧ ¬act y ∧ odd y := by
    obtain ⟨v,j,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,h,o,q⟩ := of_decide_eq_true (List.all_eq_true.mp check _ j)
    have t : v ∈ wires F :=
      u.elim (fun b => List.mem_append_right _ b) (fun b => ok.2 _ b)
    rw [actKey,oddKey]
    exact ⟨rootOfVisible ok t q,h,o⟩
  have vis : ¬Triple.quiet e := by
    intro q
    apply ne
    rw [←(TwoGap.Shear.keyNibs e).2.2,(keyZero _).mp q]
    rfl
  have d : (key e :: (V ++ S.map key)).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro m
      rcases List.mem_append.mp m with v|v
      · have := a _ v; rw [actKey] at this; exact ae this
      have := (table _ v).2.2; simp [oddKey,oe] at this
    refine List.nodup_append.mpr ⟨n,by unfold S;native_decide,?_⟩
    intro x m y t r
    exact (table y t).2.1 (r ▸ a _ m)
  have sub : key e :: (V ++ S.map key) ⊆ (base F).map key := by
    apply List.cons_subset.mpr
    exact ⟨rootOfVisible ok me vis,fun _ m =>
      (List.mem_append.mp m).elim (fun u => s u) (fun u => (table _ u).1)⟩
  have z := countExcess d sub
  rw [List.length_cons,List.length_append,List.length_map,show S.length = 8 from rfl] at z
  change V.length + 8 + 1 + over F ≤
    ((F.filter charged).map val ++ inputs.filter (fun x => !Triple.quiet x)).length at z
  rw [List.length_append,List.length_map,
      show (inputs.filter (fun x => !Triple.quiet x)).length = 12 by native_decide] at z
  omega

private theorem conflictNeeded (p : Computes F) (o : ¬evenActive F) :
    ∃ x y, TwoGap.Shear.Conflict F x y := by
  apply Classical.byContradiction
  intro none
  apply o
  intro x w
  apply ancestors (P:=fun y => act y → odd y = false) p.1 _ _ w
  · intro y v _ u
    have test : inputs.all fun a => decide (act a → odd a = false) := by native_decide
    exact of_decide_eq_true (List.all_eq_true.mp test _ v) u
  intro g m l r a
  have u := allWires p.1 m (by simp [eqn] : g.1 ∈ eqn g)
  have v := allWires p.1 m (by simp [eqn] : g.2 ∈ eqn g)
  have k : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
  by_cases h : odd (val g) = false
  · exact h
  exfalso
  apply none
  have pick : (act g.1 ∧ ¬act g.2) ∨ (act g.2 ∧ ¬act g.1) := by
    unfold odd TwoGap.Shear.parity nib at l r
    unfold odd TwoGap.Shear.parity nib val at h
    simp only [act,bne_iff_ne,val] at l r a ⊢
    bv_decide
  rcases pick with ⟨b,c⟩|⟨b,c⟩
  · have f := l b
    refine ⟨g.1,val g,u,k,b,a,?_,?_,?_⟩
    all_goals
      simp only [act,bne_iff_ne,stripe] at c
      unfold odd TwoGap.Shear.parity nib at f
      unfold odd TwoGap.Shear.parity nib val at h
      simp only [val,nib,TwoGap.Shear.parity]
      bv_decide
  have f := r b
  refine ⟨g.2,val g,v,k,b,a,?_,?_,?_⟩
  all_goals
    simp only [act,bne_iff_ne,stripe] at c
    unfold odd TwoGap.Shear.parity nib at f
    unfold odd TwoGap.Shear.parity nib val at h
    simp only [val,nib,TwoGap.Shear.parity]
    bv_decide

/-- One even offset leaves room for at most 36 active keys. A forced
    odd conflict then compresses the active projection to 27 live gates.
    All mixed low labels of the submitted circuit survive this step. -/
theorem sameMixedAt33 (ok : Computes F) (cap : (F.filter charged).length ≤ over F + 33)
    {e : Mask} (me : e ∈ wires F) (ae : ¬act e) (ne : nib 7 e ≠ 0) (oe : odd e = false) :
    ∀ x ∈ wires F, nib 0 x ≠ 0 → nib 3 x ≠ 0 →
      ∀ y ∈ wires F, nib 0 y ≠ 0 → nib 3 y ≠ 0 → nib 0 x = nib 0 y ∧ nib 3 x = nib 3 y := by
  have o : ¬evenActive F := fun h => by have := evenSubmitted ok h;omega
  obtain ⟨x,y,t⟩ := conflictNeeded ok o
  let c := Triple.high (x ^^^ y)
  obtain ⟨G,p,n,k,_⟩ := compactAt (e:=c) ok (roomAt33 ok cap me ae ne oe) t rfl
  have small := TwoGap.oneMixedOnly p n
  have lift (z : Mask) (m : z ∈ wires F) (l : nib 0 z ≠ 0) (r : nib 3 z ≠ 0) :
      ∃ g ∈ M G 0 3, nib 0 (val g) = nib 0 z ∧ nib 3 (val g) = nib 3 z := by
    have h : act z := by unfold act stripe;unfold nib at l;bv_decide
    have a : nib 0 (move c (key z)) = nib 0 z ∧ nib 3 (move c (key z)) = nib 3 z := by
      unfold nib move key c Triple.high stripe
      bv_decide
    obtain ⟨g,w,_,b,d⟩ := TwoGap.fullMixed p (.inl ⟨rfl,rfl⟩) (k _ m h)
      (by rwa [a.1]) (by rwa [a.2])
    exact ⟨_,w,b.trans a.1,d.trans a.2⟩
  intro u m a b v j d f
  obtain ⟨g,q,r,s⟩ := lift _ m a b
  obtain ⟨h,l,w,z⟩ := lift _ j d f
  have pos := List.length_pos_of_mem q
  obtain ⟨a0,r0⟩ := List.length_eq_one_iff.mp (show (M G 0 3).length = 1 by omega)
  rw [r0] at q l
  have gh : g = h := (List.mem_singleton.mp q).trans (List.mem_singleton.mp l).symm
  subst h
  exact ⟨r.symm.trans w,s.symm.trans z⟩

end
end MC.Cut.Strip.Fold.Triad.Exterior
