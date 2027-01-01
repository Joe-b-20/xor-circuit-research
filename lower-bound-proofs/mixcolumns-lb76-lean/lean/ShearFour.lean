import ShearBoth
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
theorem ownFit (p : Valid F) (s : Triple.Pair i j) (L : List Gate) (W : Gate → Mask)
    (sub : L ⊆ F) (nd : L.Nodup)
    (cond : ∀ g ∈ L, Triple.helper g ∧ nib j (val g) ≠ 0 ∧ (W g = g.1 ∨ W g = g.2) ∧ nib j (W g) = 0)
    (fit : ∃ f : Nib → Nib, (f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y) ∧
      ∀ g ∈ L, f (nib i (W g)) = nib 7 (W g)) :
    5 + L.length + (F.filter (own j)).length ≤ (F.filter Triple.helper).length := by
  obtain ⟨f,l,agrees⟩ := fit
  obtain ⟨B,n,c,k⟩ := LostFirst.eraseFit p (i:=j) (j:=i) (s.symm.imp And.symm And.symm) f l
  have lost (g : Gate) (m : g ∈ L) : ¬B g := by
    obtain ⟨_,_,a,b⟩ := cond g m
    exact k g _ a b (agrees g m)
  let A : Gate → Bool := fun g => decide (g ∈ L)
  have d : L.length ≤ (F.filter A).length :=
    subLen nd (fun _ m => List.mem_filter.mpr ⟨sub m,decide_eq_true m⟩)
  have t (G : List Gate) : (G.filter B).length + (G.filter A).length +
      (G.filter (own j)).length ≤ (G.filter Triple.helper).length := by
    induction G with
    | nil => simp
    | cons e G ih =>
      have bp : B e → Triple.helper e ∧ nib j (val e) ≠ 0 := c e
      have ap : A e → Triple.helper e ∧ nib j (val e) ≠ 0 ∧ ¬B e := by
        intro a
        have m := of_decide_eq_true a
        exact ⟨(cond e m).1,(cond e m).2.1,lost e m⟩
      have z : own j e → Triple.helper e ∧ nib j (val e) = 0 := by
        intro u
        obtain ⟨w,r⟩ := Bool.and_eq_true_iff.mp u
        exact ⟨w,beq_iff_eq.mp r⟩
      rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have := t F
  omega

theorem ownDim (p : Valid F) (s : Triple.Pair i j) :
    ∃ V : List Nib, 5 + V.length + (F.filter (own j)).length ≤ (F.filter Triple.helper).length ∧
      (∀ x ∈ wires F, nib j x ≠ 0 → nib i x ∈ nibSums V) := by
  obtain ⟨L,sub,nd,cover⟩ := basisNib (sourceGates F j) (fun g => nib i (parent0 j g))
  let V := L.map (fun g => nib i (parent0 j g))
  have h : L ⊆ F := fun _ m => (List.mem_filter.mp (sub.subset m)).1
  have n : L.Nodup := ((gatesND p.fr).filter _).sublist sub
  have cost := ownFit p s L (parent0 j) h n (by
    intro g m
    obtain ⟨a,b,c⟩ := of_decide_eq_true (List.mem_filter.mp (sub.subset m)).2
    refine ⟨a,b,?_,c⟩;unfold parent0;split <;> simp) (fitNib L (fun g => nib i (parent0 j g)) (fun g => nib 7 (parent0 j g)) nd)
  have view : ∀ x ∈ wires F, nib j x ≠ 0 → nib i x ∈ nibSums V :=
    fun _ m t => sourceClosure p s cover m t
  exact ⟨V,by simpa [V] using cost,view⟩

theorem threeOwn (p : Valid F) (s : Triple.Pair i j)
    (t : (F.filter Triple.helper).length ≤ 10) (m : g ∈ M F i j) :
    (F.filter (own j)).length ≤ 3 := by
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  obtain ⟨mg,v⟩ := List.mem_filter.mp m
  have a := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).1).2
  have b := bne_iff_ne.mp (Bool.and_eq_true_iff.mp v).2
  have six := sixOther p s (tailVal (List.mem_map_of_mem mg)) a b
  have cnt (L : List Gate) :
      (L.filter (pureHelper i j)).length + (L.filter (side j)).length ≤ (L.filter Triple.helper).length := by
    induction L with
    | nil => simp
    | cons u L ih =>
      have z : pureHelper i j u → Triple.helper u ∧ ¬side j u := by
        intro k
        obtain ⟨r,d⟩ := Bool.and_eq_true_iff.mp k
        have v : ¬terminal u := fun m => Triple.disjoint i si m r
        have l := (Bool.and_eq_true_iff.mp r).1
        exact ⟨by simp [Triple.helper,l,v],
          fun z => bne_iff_ne.mp (Bool.and_eq_true_iff.mp z).2 (beq_iff_eq.mp d)⟩
      have y : side j u → Triple.helper u := fun z => (Bool.and_eq_true_iff.mp z).1
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have c := cnt F
  change 6 ≤ (F.filter (side j)).length at six
  obtain ⟨V,r,w⟩ := ownDim p s
  apply Nat.le_of_not_gt
  intro bad
  have small : V.length ≤ 1 := by omega
  obtain ⟨x,u⟩ : ∃ x : Nib, V ⊆ [x] := by
    match V with
    | [] => exact ⟨0,by simp⟩
    | [x] => exact ⟨x,List.Subset.refl _⟩
    | _::_::_ => simp at small
  have closure : nibSums V ⊆ nibSums [x] := nibClosure (fun _ m => nibIncl (u m))
  have line (y : Mask) (m : y ∈ wires F) (q : nib i y ≠ 0) (d : nib j y ≠ 0) :
      nib i y = x := by
    have a := closure (w y m d)
    have z : ∀ x y : Nib, y ∈ nibSums [x] → y ≠ 0 → y = x := by native_decide
    exact z x _ a q
  have t := pureFive p s (fun y m z d e f l r => (line y m e f).trans (line z d l r).symm)
  omega

theorem size (F : List Gate) (s : Triple.Pair i j) :
    (F.filter (own j)).length + (F.filter (own i)).length + (M F i j).length =
      (F.filter Triple.helper).length := by
  unfold M
  induction F with
  | nil => rfl
  | cons g F ih =>
    have z : Triple.helper g → nib i (val g) ≠ 0 ∨ nib j (val g) ≠ 0 := by
      intro k
      have a : act (val g) := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).1
      simp only [act,stripe,bne_iff_ne] at a
      unfold nib
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    simp only [List.filter_cons,own,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    grind only [List.length_cons]

theorem fourOfMixed (p : Valid F) (s : Triple.Pair i j)
    (t : (F.filter Triple.helper).length ≤ 10) (n : 1 ≤ (M F i j).length) :
    4 ≤ (M F i j).length := by
  obtain ⟨g,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos n)
  have a := threeOwn p s t m
  have m' : g ∈ M F j i := by
    simp only [M,List.mem_filter,Bool.and_eq_true] at m ⊢
    exact ⟨m.1,⟨m.2.1.1,m.2.2⟩,m.2.1.2⟩
  have b := threeOwn p (s.symm.imp And.symm And.symm) t m'
  have := size F s
  have := jointTen p
  omega

def tagged (i j : Nat) (f : Nib → Nib → Bool) (g : Gate) :=
  Triple.helper g && f (nib i (val g)) (nib j (val g))

theorem drop (p : Valid F) (s : Triple.Pair i j)
    (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) :
    ∃ G, Valid G ∧ (G.filter Triple.helper).length ≤ 10 ∧
      (M G i j).length ≤ (M F i j).length ∧
      (G.filter (own i)).length ≤ (F.filter (own i)).length ∧
      (G.filter (own j)).length ≤ (F.filter (own j)).length := by
  have ex : ∃ g e, g ∈ F ∧ odd e ∧ hit e g := by
    apply Classical.byContradiction
    intro no
    have := rankH p (fun g e m o h => no ⟨g,e,m,o,h⟩)
    have := extra p
    omega
  obtain ⟨g,e,m,o,v⟩ := ex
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
  have cost : (G.filter Triple.helper).length ≤ 10 := by
    have u := (t.filter Triple.helper).length_le
    unfold A at u
    rw [List.filter_append,k,List.nil_append,List.filter_append,b,List.append_nil] at u
    have a := savings he o F
    have l := List.length_pos_of_mem (List.mem_filter.mpr ⟨m,v⟩)
    omega
  have bound (f : Nib → Nib → Bool) :
      (G.filter (tagged i j f)).length ≤ (F.filter (tagged i j f)).length := by
    have nil (L : List Gate) (u : L.filter Triple.helper = []) : L.filter (tagged i j f) = [] := by
      rw [List.filter_eq_nil_iff] at u ⊢
      intro g m
      have := u g m
      simp [tagged,this]
    have u := (t.filter (tagged i j f)).length_le
    unfold A at u
    rw [List.filter_append,nil _ k,List.nil_append,List.filter_append,nil _ b,List.append_nil] at u
    refine Nat.le_trans u ?_
    suffices sub : ∀ L : List Gate, ((L.map (change e)).filter (tagged i j f)).length ≤
        (L.filter (tagged i j f)).length from sub F
    intro L
    induction L with
    | nil => simp
    | cons g L ih =>
      have l : tagged i j f (change e g) → tagged i j f g := by
        simp only [tagged,Bool.and_eq_true,preserved he si,preserved he sj]
        exact fun v => ⟨helper_of_move he v.1,v.2⟩
      simp only [List.map_cons,List.filter_cons]
      grind only [List.length_cons]
  refine ⟨G,q,cost,?_,bound (fun a _ => a == 0),bound (fun _ b => b == 0)⟩
  simpa only [M,tagged,Bool.and_assoc] using bound (fun a b => a != 0 && b != 0)

theorem four (p : Valid F) (s : Triple.Pair i j)
    (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) :
    4 ≤ (M F i j).length := by
  have l := double p s d n
  obtain ⟨G,q,t,u,a,b⟩ := drop p s d n
  have := size F s
  have := size G s
  have := jointTen q
  exact Nat.le_trans (fourOfMixed q s t (by omega)) u
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
