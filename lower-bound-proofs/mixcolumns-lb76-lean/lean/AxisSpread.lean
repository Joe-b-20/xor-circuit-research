import AxisBound

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh (highOnly)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {i j : Nat}

theorem compactOwn (p : Valid F) (s : Triple.Pair i j)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g) :
    (P F i j).length = (F.filter (own j)).length := by
  rw [P,List.length_map]
  apply Nat.le_antisymm (pureLeOwn s F)
  apply subLen ((gatesND p.fr).filter _)
  intro g h
  obtain ⟨m,w⟩ := List.mem_filter.mp h
  obtain ⟨v,k⟩ := Bool.and_eq_true_iff.mp w
  have z := beq_iff_eq.mp k
  have l := (Bool.and_eq_true_iff.mp v).1
  have a := (Bool.and_eq_true_iff.mp l).1
  have u : nib i (val g) ≠ 0 := by
    unfold act stripe at a
    unfold nib at z ⊢
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  have goal : face i (val g) ∉ MC.Side.targets := by
    intro y
    have term : Triple.terminal g := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Triple.terminal,l,z,y]
    simp [Triple.helper,term] at v
  have base : face i (val g) ∉ MC.Side.base := by
    intro y
    have test : MC.Side.base.all fun t => decide (t.extractLsb' 0 4 ≠ 0 →
        t ∈ (inputs.filter (fun x => nib j x == 0)).map (face i)) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    obtain ⟨x,d,e⟩ := List.mem_map.mp
      (of_decide_eq_true (List.all_eq_true.mp test _ y) (by unfold face;bv_decide))
    obtain ⟨r,o⟩ := List.mem_filter.mp d
    have k := beq_iff_eq.mp o
    have eq : Exterior.key x = Exterior.key (val g) := by
      unfold face at e
      unfold nib at e k z
      unfold Exterior.key stripe
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    have b : inputs.all (fun x => decide (Exterior.key x = x ∨ Exterior.key x = 0)) := by native_decide
    have ne : val g ≠ 0 := by intro bad;rw [bad] at a;exact (by native_decide : ¬ act 0) a
    have o := of_decide_eq_true (List.all_eq_true.mp b _ r)
    rw [eq,fixed _ m v] at o
    exact (List.nodup_append.mp (wiresND p.fr)).2.2 _ (List.mem_map_of_mem m) _ r (o.resolve_right ne)
  exact List.mem_filter.mpr ⟨m,by simp [pureHelper,Triple.aux,base,goal,l,z]⟩

/-- No set of two low pairs covers all mixed values. -/
def Spread (F : List Gate) (i j : Nat) : Prop :=
  ∀ a b u v : Nib, ¬ (∀ x ∈ wires F, nib i x ≠ 0 → nib j x ≠ 0 →
    (nib i x = a ∧ nib j x = u) ∨ (nib i x = b ∧ nib j x = v))

theorem compactSpread (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g) :
    Spread F i j := by
  have t : Triple.Pair j i := s.symm.imp And.symm And.symm
  obtain ⟨x,m,n,r,y,k,w,z,ne⟩ := compactAxisPair p t c d l h fixed
  intro a b u v all
  have diff : u ≠ v := by
    have q := all _ m r n
    have f := all _ k z w
    bv_decide
  have lower := twoAxisSix p s (fun _ v z o => noEven p (by omega) v z o) diff all
  have upper := (compactAxisBound p s c d l h fixed).2.1
  have := compactOwn p s fixed
  omega

theorem spreadCount (p : Valid F) (s : Triple.Pair i j) (m : Spread F i j) :
    3 ≤ (M F i j).length := by
  apply Nat.le_of_not_gt;intro bad
  obtain ⟨a,b,v⟩ : ∃ a b, M F i j ⊆ [a,b] := by
    generalize M F i j = L at *
    match L with
    | [] => exact ⟨(0,0),(0,0),by simp⟩
    | [x] => exact ⟨x,x,by simp⟩
    | [x,y] => exact ⟨x,y,List.Subset.refl _⟩
    | _::_::_::_ => simp at bad;omega
  apply m (nib i (val a)) (nib i (val b)) (nib j (val a)) (nib j (val b))
  intro x w u z
  obtain ⟨g,h,_,r,t⟩ := fullMixed p s w u z
  have q := v h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl
  · exact .inl ⟨r.symm,t.symm⟩
  exact .inr ⟨r.symm,t.symm⟩

theorem fourByRank (p : Valid F) (s : Triple.Pair i j)
    (l : (F.filter Triple.live).length ≤ 28)
    (a : AxisPair F i j) (m : 3 ≤ (M F i j).length) :
    (F.filter (own j)).length ≤ 4 := by
  apply Nat.le_of_not_gt;intro high
  have t : Triple.Pair j i := s.symm.imp And.symm And.symm
  have q := oppositeAtRank p s 2 (twoSignals a) (by omega)
  rw [P,List.length_map] at q
  have := pureLeOwn t F
  have := size F s
  have := Triple.sixteen p
  have := Triple.extraCost F
  omega

theorem shearFourAt33 (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g)
    {e : Mask} (he : Triple.high e = e) (q : Valid G) (n : (G.filter Triple.live).length ≤ 28)
    (keep : ∀ x ∈ wires F, act x → move e (Exterior.key x) ∈ wires G) :
    (P G i j).length ≤ 4 := by
  have back (x : Mask) (w : x ∈ wires F) (a : nib i x ≠ 0) :
      ∃ y ∈ wires G, nib i y = nib i x ∧ nib j y = nib j x := by
    have b : act x := by
      unfold act stripe
      unfold nib at a
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    refine ⟨_,keep _ w b,?_⟩
    unfold nib move Exterior.key stripe
    unfold Triple.high stripe at he
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  have a : AxisPair G i j := by
    obtain ⟨x,v,xl,xr,y,w,yl,yr,ne⟩ := compactAxisPair p s c d l h fixed
    obtain ⟨x',v',u,r⟩ := back _ v xl
    obtain ⟨y',w',k,o⟩ := back _ w yl
    exact ⟨x',v',by rwa [u],by rwa [r],y',w',by rwa [k],by rwa [o],by rwa [u,k]⟩
  have sp : Spread G i j := by
    intro a b u v all
    apply compactSpread p s c d l h fixed a b u v
    intro x w z k
    obtain ⟨y,t,r,o⟩ := back _ w z
    exact (by rw [←r,←o];exact all _ t (by rwa [r]) (by rwa [o]))
  rw [P,List.length_map]
  exact Nat.le_trans (pureLeOwn s G) (fourByRank q s n a (spreadCount q s sp))

/-- Every odd shear must collapse two pure active wires on a five-helper side. -/
theorem fiveConflicts (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g)
    (five : 5 ≤ (F.filter (own j)).length) (u : Nib) (o : parity u) :
    ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = u ∧ nib i x ≠ 0 ∧ nib j x = 0 := by
  let e : Mask := (if u.getLsbD 0 then MC.unit 7 else 0) |||
    (if u.getLsbD 1 then MC.unit 15 else 0) ||| (if u.getLsbD 2 then MC.unit 23 else 0) |||
    (if u.getLsbD 3 then MC.unit 31 else 0)
  have he : Triple.high e = e := by unfold Triple.high stripe e MC.unit;bv_decide
  have hu : nib 7 e = u := by unfold nib e MC.unit;bv_decide
  have oe : odd e := by unfold odd;rw [hu];exact o
  obtain ⟨G,q,n,_,keep⟩ := Exterior.tightShear p.ok (by omega) he oe
  have small := shearFourAt33 p s c d l h fixed he q (by omega) keep
  apply Classical.byContradiction;intro no
  have v := preservePure p s fixed he q keep
    (fun x y a b r z => no ⟨x,y,a,b.trans hu,r,z⟩)
  have := compactOwn p s fixed
  omega

#print axioms fiveConflicts
end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
