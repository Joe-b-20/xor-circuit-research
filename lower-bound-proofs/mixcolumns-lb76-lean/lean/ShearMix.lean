import Shear
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}

def side (i : Nat) (g : Gate) := Triple.helper g && nib i (val g) != 0

theorem five (p : Computes F) (s : i = 0 ∨ i = 3) :
    5 ≤ (F.filter (side i)).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs p.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨G,h,c,_,t⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (p.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have q := Nat.le_trans (Triple.five ⟨h,c⟩ s MC.Side.lower) (t.filter _).length_le
  refine Nat.le_trans q ?_
  suffices sub : ∀ g, aux i g → side i g by
    suffices v : ∀ G : List Gate, (G.filter (aux i)).length ≤ (G.filter (side i)).length from v F
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      have := sub g
      rw [List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  intro g a
  have v : ¬Triple.terminal g := fun m => Triple.disjoint _ s m a
  have l := (Bool.and_eq_true_iff.mp a).1
  have d : nib i (val g) ≠ 0 := by
    intro n
    have y : face i (val g) ∈ MC.Side.base := by
      rw [face,n];exact (show ∀ w : Nib, w ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
    simp [aux,y] at a
  exact Bool.and_eq_true_iff.mpr ⟨by simp [Triple.helper,v,l],bne_iff_ne.mpr d⟩

theorem side_cost (p : Computes F) (s : i = 0 ∨ i = 3)
    (m : g ∈ F) (a : nib i (val g) ≠ 0) (o : odd e) (v : hit e g) :
    6 ≤ (F.filter (side i)).length := by
  have he : Triple.high e = e := by
    simp only [hit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at v
    rcases v.2 with ⟨_,rfl⟩|⟨_,rfl⟩ <;> unfold Triple.high <;> bv_decide
  obtain ⟨w,h,k⟩ := restore he p outputs (List.Subset.refl _)
  have t := five ⟨w,h⟩ s
  have b : base.filter Triple.helper = [] := by native_decide
  have empty (G : List Gate) (u : G.filter Triple.helper = []) : G.filter (side i) = [] := by
    rw [List.filter_eq_nil_iff] at u ⊢
    intro g l
    have := u g l
    simp [side,this]
  rw [List.filter_append,empty _ k,List.nil_append,List.filter_append,empty _ b,List.append_nil] at t
  have sg : side i g := by
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp v).1,bne_iff_ne.mpr a⟩
  have no : side i (change e g) = false := by simp [side,killed he o v]
  have mono (u : Gate) : side i (change e u) → side i u := by
    have b : nib i (val (change e u)) = nib i (val u) := by
      rw [change_val]
      unfold move nib
      unfold Triple.high stripe at he
      rcases s with rfl|rfl <;> bv_decide
    intro q
    simp only [side,b,Bool.and_eq_true] at q ⊢
    exact ⟨helper_of_move he q.1,q.2⟩
  have sub (G : List Gate) :
      ((G.map (change e)).filter (side i)).length + (if g ∈ G then 1 else 0) ≤
      (G.filter (side i)).length := by
    induction G with
    | nil => simp
    | cons u G ih =>
      have := mono u
      simp only [List.map_cons,List.filter_cons,List.mem_cons]
      grind only [List.length_cons]
  have := sub F
  rw [if_pos m] at this
  omega

theorem noEven (p : Valid F) (n : (F.filter highOnly).length ≤ 4)
    (m : x ∈ wires F) (u : act x = false) (o : odd x = false) : nib 7 x = 0 := by
  have k := known p m u o
  have := extra p
  have z : evens F = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [z,nibSums] using k

theorem six (p : Valid F) (s : Triple.Pair i j) (n : (F.filter highOnly).length ≤ 4) :
    6 ≤ (F.filter (side i)).length := by
  apply Nat.le_of_not_gt
  intro l
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have separate (x : Mask) (m : x ∈ wires F) (a : nib i x ≠ 0) : nib j x = 0 := by
    apply Classical.byContradiction; intro b
    exact Nat.not_le_of_gt l (sixOther p (s.symm.imp And.symm And.symm) m b a)
  have span (x : Mask) (m : x ∈ wires F) : nib i x ≠ 0 → nib 7 x = 0 := by
    apply ancestors (P:=fun y => nib i y ≠ 0 → nib 7 y = 0) p.ok.1 _ _ m
    · intro y v _ u
      have test : inputs.all fun a => decide (nib i a ≠ 0 → nib 7 a = 0) := by
        rcases si with rfl|rfl <;> native_decide
      exact of_decide_eq_true (List.all_eq_true.mp test _ v) u
    intro g v left right u
    obtain ⟨ga,gb⟩ := Flow.parents p v
    have gv : val g ∈ wires F := tailVal (List.mem_map_of_mem v)
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    have j0 := separate _ gv u
    have ae : act (val g) := by
      simp only [act,bne_iff_ne,stripe]
      unfold nib at u
      rcases si with rfl|rfl <;> bv_decide
    have pair (y : Mask) (z : Mask) (m : y ∈ wires F) (mz : z ∈ wires F)
        (q : y = g.1 ∧ z = g.2 ∨ y = g.2 ∧ z = g.1) (i0 : nib i y = 0)
        (nz : nib i z ≠ 0) (z0 : nib 7 z = 0) : nib 7 y = 0 := by
      have jz := separate _ mz nz
      have jy : nib j y = 0 := by rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
      have ya : act y = false := by
        simp only [act,bne_eq_false_iff_eq,stripe]
        unfold nib at i0 jy
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
      by_cases o : odd y = false
      · exact noEven p n m ya o
      have t : odd y := by simpa using o
      have ee : odd (Triple.high y) := by
        unfold odd parity nib at t
        unfold odd parity nib Triple.high stripe
        bv_decide
      have d : odd (val g) := by
        unfold odd
        rw [val,nibXor]
        unfold odd at t
        rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [z0,t]
      have hn : ¬Triple.terminal g := fun k => by simp [term_even k] at d
      have yc : ¬Triple.quiet y := by
        intro b
        have h := beq_iff_eq.mp (Bool.and_eq_true_iff.mp b).2
        unfold odd parity nib at t
        unfold Triple.high stripe at h
        bv_decide
      have zc : ¬Triple.quiet z := by
        intro b
        have h : act z = false := by simpa using (Bool.and_eq_true_iff.mp b).1
        simp only [act,stripe,bne_eq_false_iff_eq] at h
        unfold nib at nz
        rcases si with rfl|rfl <;> bv_decide
      have h : hit (Triple.high y) g := by
        rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          simp [hit,ya,Triple.helper,Triple.live,Triple.feed,ae,yc,zc,hn]
      exact (Nat.not_le_of_gt l (side_cost p.ok si v u ee h)).elim
    rw [val,nibXor]
    by_cases a : nib i g.1 = 0
    · have b : nib i g.2 ≠ 0 := by bv_decide
      rw [pair _ _ ga gb (.inl ⟨rfl,rfl⟩) a b (right b),right b];rfl
    by_cases b : nib i g.2 = 0
    · rw [pair _ _ gb ga (.inr ⟨rfl,rfl⟩) b a (left a),left a];rfl
    rw [left a,right b];rfl
  have test : row i ∈ outputs ∧ nib i (row i) ≠ 0 ∧ nib 7 (row i) ≠ 0 := by
    rcases si with rfl|rfl <;> native_decide
  exact test.2.2 (span _ (p.ok.2 _ test.1) test.2.1)

theorem strict (p : Valid F) (s : Triple.Pair i j)
    (line : ∀ x ∈ wires F, nib i x ≠ 0 → nib j x = 0) :
    46 ≤ (F.filter (fun g => !Triple.quiet (val g))).length := by
  have count := Seventh.counts F
  have incoming := fourteen p
  have t := Triple.sixteen p
  have h := Triple.extraCost F
  have hf := highFour p
  by_cases small : (F.filter Triple.helper).length ≤ 10
  · have := visible47 p small;omega
  by_cases low : (F.filter highOnly).length ≤ 4
  · have a := six p s low
    have b := six p (s.symm.imp And.symm And.symm) low
    have split (G : List Gate) (sub : G ⊆ F) :
        (G.filter (side i)).length + (G.filter (side j)).length ≤ (G.filter Triple.helper).length := by
      induction G with
      | nil => simp
      | cons g G ih =>
        obtain ⟨m,u⟩ := List.cons_subset.mp sub
        have z := ih u
        have v : side i g → side j g → False := by
          intro l r
          exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp r).2
            (line _ (tailVal (List.mem_map_of_mem m)) (bne_iff_ne.mp (Bool.and_eq_true_iff.mp l).2))
        have x : side i g → Triple.helper g := fun k => (Bool.and_eq_true_iff.mp k).1
        have y : side j g → Triple.helper g := fun k => (Bool.and_eq_true_iff.mp k).1
        rw [List.filter_cons,List.filter_cons,List.filter_cons]
        grind only [List.length_cons]
    have := split F (List.Subset.refl _)
    omega
  omega
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
