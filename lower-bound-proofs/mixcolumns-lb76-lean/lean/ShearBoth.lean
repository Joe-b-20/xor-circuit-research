import ShearMix
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
def own (j : Nat) (g : Gate) := Triple.helper g && nib j (val g) == 0
theorem preserved (he : Triple.high e = e) (s : i = 0 ∨ i = 3) (g : Gate) :
    nib i (val (change e g)) = nib i (val g) := by
  rw [change_val]
  unfold move nib
  unfold Triple.high stripe at he
  rcases s with rfl|rfl <;> bv_decide

theorem own_cost (p : Valid F) (s : Triple.Pair i j) (line : simple F i j)
    (m : g ∈ F) (a : nib j (val g) = 0) (o : odd e) (v : hit e g) :
    6 ≤ (F.filter (own j)).length := by
  have he : Triple.high e = e := by
    simp only [hit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at v
    rcases v.2 with ⟨_,rfl⟩|⟨_,rfl⟩ <;> unfold Triple.high <;> bv_decide
  obtain ⟨w,h,k⟩ := restore he p.ok outputs (List.Subset.refl _)
  let A := outputs.map (fixOut e) ++ (F.map (change e) ++ base)
  have r : Computes A := ⟨w,h⟩
  have run : containsAll (0 :: inputs) A :=
    Ripple.fromInputs r.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨G,hg,c,_,t⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (r.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have q : Valid G := ⟨hg,c⟩
  have b : base.filter Triple.helper = [] := by native_decide
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have sj : j = 0 ∨ j = 3 := s.symm.imp And.right And.right
  have view (x : Mask) (m : x ∈ wires G) (u : nib i x ≠ 0) (l : nib j x ≠ 0) :
      ∃ y ∈ wires F, nib i y = nib i x ∧ nib j y = nib j x := by
    obtain ⟨g,m,d,f,w⟩ := helperSource q s m u l
    have a := (t.filter Triple.helper).subset (List.mem_filter.mpr ⟨m,d⟩)
    unfold A at a
    rw [List.filter_append,k,List.nil_append,List.filter_append,b,List.append_nil] at a
    obtain ⟨g,v,rfl⟩ := List.mem_map.mp (List.mem_filter.mp a).1
    rw [preserved he si] at f
    rw [preserved he sj] at w
    exact ⟨_,tailVal (List.mem_map_of_mem v),f,w⟩
  have z : simple G i j := by
    intro x m y n a b c d
    obtain ⟨x',m',a',b'⟩ := view x m a b
    obtain ⟨y',n',c',d'⟩ := view y n c d
    rw [←a',←c']
    exact line _ m' _ n' (a'.symm ▸ a) (b'.symm ▸ b) (c'.symm ▸ c) (d'.symm ▸ d)
  have cnt (L : List Gate) : (L.filter (pureHelper i j)).length ≤ (L.filter (own j)).length := by
    induction L with
    | nil => simp
    | cons u L ih =>
      have z : pureHelper i j u → own j u := by
        intro a
        obtain ⟨r,d⟩ := Bool.and_eq_true_iff.mp a
        have v : ¬terminal u := fun m => Triple.disjoint i si m r
        have l := (Bool.and_eq_true_iff.mp r).1
        exact Bool.and_eq_true_iff.mpr ⟨by simp [Triple.helper,l,v],d⟩
      rw [List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have t := Nat.le_trans (pureFive q s z) (Nat.le_trans (cnt G) (t.filter _).length_le)
  unfold A at t
  have empty (G : List Gate) (u : G.filter Triple.helper = []) : G.filter (own j) = [] := by
    rw [List.filter_eq_nil_iff] at u ⊢
    intro g l
    have := u g l
    simp [own,this]
  rw [List.filter_append,empty _ k,List.nil_append,List.filter_append,empty _ b,List.append_nil] at t
  have sg : own j g := by
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp v).1,beq_iff_eq.mpr a⟩
  have no : own j (change e g) = false := by simp [own,killed he o v]
  have mono (u : Gate) : own j (change e u) → own j u := by
    have b : nib j (val (change e u)) = nib j (val u) := by
      rw [change_val]
      unfold move nib
      unfold Triple.high stripe at he
      rcases sj with rfl|rfl <;> bv_decide
    intro q
    simp only [own,b,Bool.and_eq_true] at q ⊢
    exact ⟨helper_of_move he q.1,q.2⟩
  have sub (G : List Gate) :
      ((G.map (change e)).filter (own j)).length + (if g ∈ G then 1 else 0) ≤
      (G.filter (own j)).length := by
    induction G with
    | nil => simp
    | cons u G ih =>
      have := mono u
      simp only [List.map_cons,List.filter_cons,List.mem_cons]
      grind only [List.length_cons]
  have := sub F
  rw [if_pos m] at this
  omega

theorem invisibleH (_p : Computes F) (n : ∀ h e, h ∈ F → odd e → hit e h → False)
    (m : g ∈ F) (t : Triple.helper g)
    (v : (act x = false ∧ (x = g.1 ∨ x = g.2))) : odd x = false := by
  apply Classical.byContradiction; intro h
  have o : odd (Triple.high x) := by
    unfold odd parity nib at h
    unfold odd parity nib Triple.high stripe
    bv_decide
  have d : hit (Triple.high x) g := by
    rcases v with ⟨s,rfl|rfl⟩ <;> simp [hit,t,s]
  exact n _ _ m o d

theorem evenH (p : Computes F) (n : ∀ h e, h ∈ F → odd e → hit e h → False)
    (m : x ∈ wires F) (t : act x) : odd x = false := by
  suffices act x → odd x = false from this t
  apply ancestors (P:=fun y => act y → odd y = false) p.1 _ _ m
  · intro y v _ u
    have test : inputs.all fun a => decide (act a → odd a = false) := by native_decide
    exact of_decide_eq_true (List.all_eq_true.mp test _ v) u
  intro g v l r a
  apply Classical.byContradiction; intro h
  have b : Triple.helper g := by
    have d : Triple.terminal g = false := by
      have j := term_even (g:=g)
      grind
    have s : Triple.quiet g.1 = false ∧ Triple.quiet g.2 = false := by
      simp only [Triple.quiet,Bool.and_eq_false_iff,Bool.not_eq_false',beq_eq_false_iff_ne]
      unfold odd parity nib act stripe at l r
      unfold val act stripe at a
      unfold val odd parity nib at h
      unfold act Triple.high stripe
      bv_decide
    simp [Triple.helper,Triple.live,Triple.feed,a,s.1,s.2,d]
  have u : odd g.1 = false := by
    by_cases c : act g.1
    · exact l c
    · exact invisibleH p n v b ⟨by simpa using c, .inl rfl⟩
  have w : odd g.2 = false := by
    by_cases c : act g.2
    · exact r c
    · exact invisibleH p n v b ⟨by simpa using c, .inr rfl⟩
  unfold val odd parity nib at h
  unfold odd parity nib at u w
  bv_decide

theorem rankH (p : Valid F) (n : ∀ h e, h ∈ F → odd e → hit e h → False) :
    3 ≤ (evens F).length := by
  have span (x : Mask) (m : x ∈ wires F) (t : act x) : nib 7 x ∈ nibSums (evens F) := by
    revert t
    apply ancestors (P:=fun z => act z → nib 7 z ∈ nibSums (evens F)) p.ok.1 _ _ m
    · intro y v _ u
      have test : inputs.all fun a => decide (act a → nib 7 a = 0) := by native_decide
      have e := (of_decide_eq_true ((List.all_eq_true.mp test) y v)) u
      rw [e];exact nibZero _
    intro g v l r u
    have a := (Flow.parents p v).1
    have b := (Flow.parents p v).2
    have c := evenH p.ok n (x:=val g) (List.mem_append.mpr (.inl (List.mem_map_of_mem v))) u
    have e : act g.1 ∨ act g.2 := by
      simp only [act,stripe,bne_iff_ne,val] at u ⊢
      bv_decide
    have d : odd g.1 = odd g.2 := by
      unfold odd parity nib val at c
      unfold odd parity nib
      bv_decide
    rw [val,nibXor]
    apply nibAdd
    · by_cases k : act g.1
      · exact l k
      · exact known p a (by simpa using k) (d.trans (evenH p.ok n b (e.resolve_left k)))
    · by_cases k : act g.2
      · exact r k
      · exact known p b (by simpa using k) (d.symm.trans (evenH p.ok n a (e.resolve_right k)))
  have inc : ([3,6,12] : List Nib) ⊆ nibSums (evens F) := by
    intro y j
    let T : List Mask := [row 0,row 8,row 16]
    have t : [3,6,12] ⊆ T.map (nib 7) := by unfold T;native_decide
    have test : T.all fun y => decide (y ∈ outputs ∧ act y) := by unfold T;native_decide
    obtain ⟨z,e,rfl⟩ := List.mem_map.mp (t j)
    obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp test _ e)
    exact span _ (p.ok.2 _ a) b
  have h := subLen (by decide : (nibSums [3,6,12]).Nodup) (nibClosure inc)
  rw [nibSize,nibSize,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  exact h

theorem purely (p : Valid F) (s : Triple.Pair i j) (line : simple F i j)
    (n : (F.filter highOnly).length ≤ 4)
    (m : g ∈ F) (a : nib j (val g) = 0) (o : odd e) (v : hit e g) :
    12 ≤ (F.filter Triple.helper).length := by
  have := own_cost p s line m a o v
  have := six p (s.symm.imp And.symm And.symm) n
  have cnt (L : List Gate) :
      (L.filter (own j)).length + (L.filter (side j)).length ≤ (L.filter Triple.helper).length := by
    induction L with
    | nil => simp
    | cons u L ih =>
      simp only [List.filter_cons,own,side,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
      grind only [List.length_cons]
  have := cnt F
  omega

theorem double (p : Valid F) (s : Triple.Pair i j) (d : (F.filter highOnly).length ≤ 4)
    (t : (F.filter Triple.helper).length ≤ 11) :
    2 ≤ (M F i j).length := by
  apply Nat.le_of_not_gt
  intro z
  have unique (g h : Gate) (a : g ∈ M F i j) (b : h ∈ M F i j) : g = h := by
    have u : ∀ L : List Gate, L.length < 2 → g ∈ L → h ∈ L → g = h := by
      intro L
      match L with
      | [] => simp
      | [x] => simp;grind
      | _::_::_ => simp;omega
    exact u _ z a b
  have align (x : Mask) (m : x ∈ wires F) (y : Mask) (n : y ∈ wires F)
      (a : nib i x ≠ 0) (b : nib j x ≠ 0) (c : nib i y ≠ 0) (v : nib j y ≠ 0) :
      face i x = face i y ∧ nib j x = nib j y := by
    have take (x : Mask) (m : x ∈ wires F) (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
        ∃ g ∈ M F i j, face i (val g) = face i x ∧ nib j (val g) = nib j x := by
      obtain ⟨g,h,l,y,w⟩ := (rawOrLive p s m).resolve_left (fun v => v.2.elim b a)
      have r : nib i (val g) = nib i x := by unfold face at y;bv_decide
      have e : nib i (val g) ≠ 0 := r ▸ a
      have u : nib j (val g) ≠ 0 := w ▸ b
      have q : ¬Triple.terminal g := by
        intro k
        have f := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).2
        simp only [Bool.and_eq_true,beq_iff_eq] at f
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only
      refine ⟨g,List.mem_filter.mpr ⟨h,?_⟩,y,w⟩
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨by simp [Triple.helper,l,q],bne_iff_ne.mpr e⟩,bne_iff_ne.mpr u⟩
    obtain ⟨g,r,e,u⟩ := take x m a b
    obtain ⟨h,k,f,w⟩ := take y n c v
    have eq := unique g h r k
    subst h
    exact ⟨e.symm.trans f,u.symm.trans w⟩
  have si : simple F i j := by
    intro x m y n a b c v
    have f := (align x m y n a b c v).1
    unfold face at f
    bv_decide
  have sj : simple F j i := fun x m y n a b c v => (align x m y n b a v c).2
  suffices h : ∀ g e, g ∈ F → odd e → hit e g → False by
    have := rankH p h
    have := extra p
    omega
  intro g e m o h
  by_cases a : nib j (val g) = 0
  · have := purely p s si d m a o h
    omega
  by_cases b : nib i (val g) = 0
  · have := purely p (s.symm.imp And.symm And.symm) sj d m b o h
    omega
  have mg : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  obtain ⟨l,r⟩ := Flow.parents p m
  simp only [hit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  rcases h.2 with ⟨c,rfl⟩|⟨c,rfl⟩
  · simp only [act,bne_eq_false_iff_eq,stripe] at c
    have u : nib i g.2 = nib i (val g) ∧ nib j g.2 = nib j (val g) := by
      unfold nib val;rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    have f := (align _ mg _ r b a (u.1.symm ▸ b) (u.2.symm ▸ a)).1
    unfold face val nib at f
    unfold odd parity nib Triple.high stripe at o
    bv_decide
  · simp only [act,bne_eq_false_iff_eq,stripe] at c
    have u : nib i g.1 = nib i (val g) ∧ nib j g.1 = nib j (val g) := by
      unfold nib val;rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    have f := (align _ mg _ l b a (u.1.symm ▸ b) (u.2.symm ▸ a)).1
    unfold face val nib at f
    unfold odd parity nib Triple.high stripe at o
    bv_decide
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
