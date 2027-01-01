import ProjectionCertificate
import AllTen
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
variable {e : Mask}

def parity (a : Nib) := a.getLsbD 0 ^^ a.getLsbD 1 ^^ a.getLsbD 2 ^^ a.getLsbD 3
def odd (x : Mask) := parity (nib 7 x)
def move (e x : Mask) := if odd x then x ^^^ e else x
def change (e : Mask) (g : Gate) : Gate := (move e g.1,move e g.2)

@[simp] theorem change_val (e : Mask) (g : Gate) : val (change e g) = move e (val g) := by
  unfold change
  change move e g.1 ^^^ move e g.2 = move e (g.1 ^^^ g.2)
  unfold move odd parity nib
  bv_decide

theorem term_even (ht : Triple.terminal g) : odd (val g) = false := by
  have c : MC.Side.targets.all (fun a => !(a.getLsbD 4 ^^ a.getLsbD 5 ^^ a.getLsbD 6 ^^ a.getLsbD 7)) := by native_decide
  have d (i : Nat) (u : MC.Side.targets.contains (face i (val g))) : odd (val g) = false := by
    have r := List.all_eq_true.mp c _ (List.contains_iff_mem.mp u)
    unfold odd parity
    unfold face at r
    bv_decide
  simp only [Triple.terminal,Bool.and_eq_true,Bool.or_eq_true] at ht
  exact ht.2.elim (fun a => d 0 a.2) (fun a => d 3 a.2)

@[simp] theorem move_act (he : Triple.high e = e) (x : Mask) : act (move e x) = act x := by
  unfold Triple.high stripe at he
  unfold move act stripe
  bv_decide
theorem move_quiet (h : Triple.quiet x) : Triple.quiet (move e x) := by
  have t : odd x = false := by
    unfold Triple.quiet Triple.high stripe at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    unfold odd parity nib
    bv_decide
  simpa only [move,t,Bool.false_eq_true,if_false]

def hit (e : Mask) (g : Gate) := Triple.helper g &&
  ((!act g.1 && Triple.high g.1 == e) || (!act g.2 && Triple.high g.2 == e))

theorem helper_of_move (he : Triple.high e = e) (h : Triple.helper (change e g)) :
    Triple.helper g := by
  have l : Triple.live (change e g) := (Bool.and_eq_true _ _ |>.mp h).1
  have l' : Triple.live g := by
    simp only [Triple.live,Triple.feed,change_val,move_act he,Bool.and_eq_true] at l ⊢
    have q1 : Triple.quiet g.1 → Triple.quiet (change e g).1 := move_quiet
    have q2 : Triple.quiet g.2 → Triple.quiet (change e g).2 := move_quiet
    grind
  refine Bool.and_eq_true _ _ |>.mpr ⟨l',?_⟩
  by_cases t : Triple.terminal g
  · have u : Triple.terminal (change e g) := by
      have v : val (change e g) = val g := by simp [move,term_even t]
      unfold Triple.terminal at t ⊢
      rw [l,v]
      rw [l'] at t
      exact t
    simp [Triple.helper,u] at h
  · simp [t]

theorem killed (he : Triple.high e = e) (o : odd e) (h : hit e g) : Triple.helper (change e g) = false := by
  have aux (x : Mask) (a : act x = false) (b : Triple.high x = e) : Triple.quiet (move e x) := by
    have t : odd x := by
      subst e
      unfold odd parity nib Triple.high stripe at o
      unfold odd parity nib
      bv_decide
    have c : Triple.high (move e x) = 0 := by
      rw [move,if_pos t]
      unfold Triple.high stripe at b he ⊢
      bv_decide
    simp [Triple.quiet,move_act he,a,c]
  simp only [hit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,beq_iff_eq] at h
  have a : act (val g) := (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp h.1).1)).1
  rcases h.2 with u|u
  · have v : Triple.quiet (change e g).1 := aux _ u.1 u.2
    simp [Triple.helper,Triple.live,Triple.feed,v]
  · have v : Triple.quiet (change e g).2 := aux _ u.1 u.2
    simp [Triple.helper,Triple.live,Triple.feed,v]

theorem savings (he : Triple.high e = e) (o : odd e) (F : List Gate) :
    ((F.map (change e)).filter Triple.helper).length + (F.filter (hit e)).length ≤
    (F.filter Triple.helper).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have a := helper_of_move (g:=g) he
    have b := killed (g:=g) he o
    have c : hit e g → Triple.helper g := fun h => (Bool.and_eq_true _ _ |>.mp h).1
    simp only [List.map_cons,List.filter_cons]
    split <;> split <;> split <;> grind
def base : List Gate := [(0x80,0x80808000), (0x8000,0x80800000), (0x80,0x80800000), (0x800000,0x80000000), (0x80,0x80008000), (0x8000,0x80000000), (0x80,0x80000000), (0x80,0x808000), (0x8000,0x800000), (0x80,0x800000), (0x80,0x8000),(unit 7,unit 7)]
theorem base_cov (hx : Triple.high x = x) : x ∈ wires base := by
  have d : x = 0x0 ∨ x = 0x80 ∨ x = 0x8000 ∨ x = 0x8080 ∨ x = 0x800000 ∨ x = 0x800080 ∨ x = 0x808000 ∨ x = 0x808080 ∨ x = 0x80000000 ∨ x = 0x80000080 ∨ x = 0x80008000 ∨ x = 0x80008080 ∨ x = 0x80800000 ∨ x = 0x80800080 ∨ x = 0x80808000 ∨ x = 0x80808080 := by unfold Triple.high stripe at hx; bv_decide
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> native_decide

theorem base_move (he : Triple.high e = e) (m : x ∈ inputs) : move e x ∈ wires base := by
  have c : inputs.all (fun a => !odd a || Triple.high a == a) := by native_decide
  have d := List.all_eq_true.mp c _ m
  simp at d
  rcases d with l|l
  · simp only [move,l,Bool.false_eq_true,if_false]
    exact List.mem_append.mpr (.inr m)
  · apply base_cov
    unfold move
    unfold Triple.high stripe at l he ⊢
    bv_decide

theorem run (he : Triple.high e = e) (wf : wellFormed F) :
    wellFormed (F.map (change e) ++ base) ∧
    ∀ x ∈ wires F, move e x ∈ wires (F.map (change e) ++ base) := by
  induction F with
  | nil => exact ⟨by change wellFormed base; native_decide,fun _ m => base_move he m⟩
  | cons g F ih =>
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
    obtain ⟨c,f⟩ := ih w
    simp only [List.map_cons,List.cons_append]
    refine ⟨wf_cons.mpr ⟨⟨f _ a,f _ b⟩,c⟩,?_⟩
    intro x m
    rw [show wires (g :: F) = val g :: wires F from rfl,List.mem_cons] at m
    rw [show wires (change e g :: (F.map (change e) ++ base)) =
      val (change e g) :: wires (F.map (change e) ++ base) from rfl,List.mem_cons,change_val]
    exact m.imp (fun l => congrArg _ l) (f _)

def fixOut (e y : Mask) : Gate := (move e y, if odd y then e else 0)

theorem after (F G : List Gate) : wires G ⊆ wires (F ++ G) := by
  simp only [wires,List.map_append,List.append_assoc]
  intro _ m
  exact List.mem_append.mpr (.inr m)

theorem restore (he : Triple.high e = e) (p : Computes F) (L : List Mask) (s : L ⊆ outputs) :
    wellFormed (L.map (fixOut e) ++ (F.map (change e) ++ base)) ∧
    L ⊆ wires (L.map (fixOut e) ++ (F.map (change e) ++ base)) ∧
    (L.map (fixOut e)).filter Triple.helper = [] := by
  obtain ⟨w,f⟩ := run he p.1
  induction L with
  | nil => exact ⟨w,by simp,by simp⟩
  | cons y L ih =>
    have m := s (List.mem_cons_self (a:=y) (l:=L))
    obtain ⟨u,v,k⟩ := ih (fun _ a => s (List.mem_cons_of_mem _ a))
    have a := f _ (p.2 y m)
    have b : (fixOut e y).2 ∈ wires base := by
      apply base_cov
      unfold fixOut
      split <;> first | exact he | change Triple.high 0 = 0;decide
    have c : val (fixOut e y) = y := by unfold val fixOut move; bv_decide
    have d : Triple.helper (fixOut e y) = false := by
      have test : outputs.all (fun z => !odd z || !act z) := by native_decide
      have t := List.all_eq_true.mp test _ m
      simp at t
      rcases t with t|t
      · have r : Triple.quiet (fixOut e y).2 := by simp [fixOut,t]; rfl
        simp [Triple.helper,Triple.live,Triple.feed,r]
      · simp [Triple.helper,Triple.live,c,t]
    simp only [List.map_cons,List.cons_append,List.filter_cons,d,Bool.false_eq_true,if_false,k]
    refine ⟨wf_cons.mpr ⟨⟨after _ _ a,after _ _ (after _ _ b)⟩,u⟩,?_,trivial⟩
    intro z h
    simp only [wires,List.map_cons,List.cons_append,List.mem_cons,c]
    exact (List.mem_cons.mp h).imp id (fun h => v h)

theorem budget (he : Triple.high e = e) (o : odd e) (p : Computes F) :
    10 + (F.filter (hit e)).length ≤ (F.filter Triple.helper).length := by
  obtain ⟨w,h,k⟩ := restore he p outputs (List.Subset.refl _)
  have t := (allPrograms ⟨w,h⟩).1
  have b : base.filter Triple.helper = [] := by native_decide
  rw [List.filter_append,k,List.nil_append,List.filter_append,b,List.append_nil] at t
  exact Nat.le_trans (Nat.add_le_add_right t _) (savings he o F)

theorem invisible (p : Computes F) (n : (F.filter Triple.helper).length ≤ 10)
    (m : g ∈ F) (t : Triple.helper g)
    (v : (act x = false ∧ (x = g.1 ∨ x = g.2))) : odd x = false := by
  apply Classical.byContradiction; intro h
  have o : odd (Triple.high x) := by
    unfold odd parity nib at h
    unfold odd parity nib Triple.high stripe
    bv_decide
  have b := budget (e:=Triple.high x) (by unfold Triple.high; bv_decide) o p
  have d : hit (Triple.high x) g := by
    rcases v with ⟨s,rfl|rfl⟩ <;> simp [hit,t,s]
  have k := List.length_pos_of_mem (List.mem_filter.mpr ⟨m,d⟩)
  omega

theorem even (p : Computes F) (n : (F.filter Triple.helper).length ≤ 10)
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
    · exact invisible p n v b ⟨by simpa using c, .inl rfl⟩
  have w : odd g.2 = false := by
    by_cases c : act g.2
    · exact r c
    · exact invisible p n v b ⟨by simpa using c, .inr rfl⟩
  unfold val odd parity nib at h
  unfold odd parity nib at u w
  bv_decide

open Seventh

def labels (F : List Gate) := (F.filter highOnly).map (fun g => nib 7 (val g))
def evens (F : List Gate) := (labels F).filter (fun a => !parity a)

theorem label_of (p : Valid F) (m : x ∈ wires F)
    (a : Seventh.shape.key x ≠ 0) (b : Seventh.shape.key x ∉ inputs.map Seventh.shape.key)
    (c : Seventh.shape.key x &&& (stripe 0 ||| stripe 3) = 0) :
    nib 7 x ∈ labels F := by
  obtain ⟨g,d,t⟩ := List.mem_map.mp (signature p m a b c)
  refine List.mem_map.mpr ⟨g,d,?_⟩
  simp only [Seventh.shape,stripe] at t
  unfold nib
  bv_decide

theorem extra (p : Valid F) : 4 + (evens F).length ≤ (F.filter highOnly).length := by
  have cap : (primary (col 7)).all (fun a =>
      decide (Seventh.shape.key a ≠ 0 ∧ Seventh.shape.key a ∉ inputs.map Seventh.shape.key ∧
      Seventh.shape.key a &&& (stripe 0 ||| stripe 3) = 0 ∧ odd a)) := by native_decide
  have nd : ((primary (col 7)).map (nib 7)).Nodup := by native_decide
  have inc : (primary (col 7)).map (nib 7) ⊆ (labels F).filter parity := by
    intro a j
    obtain ⟨t,d,rfl⟩ := List.mem_map.mp j
    obtain ⟨c,i,x,y⟩ := of_decide_eq_true (List.all_eq_true.mp cap _ d)
    exact List.mem_filter.mpr ⟨label_of p (p.ok.2 _ (RankEdit.over 7 (by decide) d)) c i x,y⟩
  have := subLen nd inc
  rw [show ((primary (col 7)).map (nib 7)).length = 4 by native_decide] at this
  have split (L : List Nib) : (L.filter parity).length + (L.filter (fun a => !parity a)).length = L.length := by
    induction L with
    | nil => rfl
    | cons a L ih => cases d : parity a <;> simp [d] <;> omega
  unfold evens
  apply Nat.le_trans (Nat.add_le_add_right this _)
  rw [split,labels,List.length_map]; exact Nat.le_refl _

theorem known (p : Valid F) (m : x ∈ wires F) (u : act x = false)
    (o : odd x = false) : nib 7 x ∈ nibSums (evens F) := by
  by_cases q : nib 7 x = 0
  · rw [q];exact nibZero _
  apply nibIncl
  apply List.mem_filter.mpr
  refine ⟨label_of p m ?_ ?_ ?_,by unfold odd at o;simp [o]⟩
  · simp only [Seventh.shape,stripe]
    unfold nib at q
    bv_decide
  · intro b
    obtain ⟨y,d,t⟩ := List.mem_map.mp b
    have tab : inputs.all (fun a => odd a || (nib 7 a == 0)) := by native_decide
    have r := List.all_eq_true.mp tab _ d
    simp only [Bool.or_eq_true,beq_iff_eq] at r
    simp only [Seventh.shape,stripe] at t
    unfold odd parity nib at o r
    unfold nib at q
    bv_decide
  · simp only [Seventh.shape,stripe]
    simp only [act,stripe,bne_eq_false_iff_eq] at u
    bv_decide

theorem rank (p : Valid F) (n : (F.filter Triple.helper).length ≤ 10) :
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
    have c := even p.ok n (x:=val g) (List.mem_append.mpr (.inl (List.mem_map_of_mem v))) u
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
      · exact known p a (by simpa using k) (d.trans (even p.ok n b (e.resolve_left k)))
    · by_cases k : act g.2
      · exact r k
      · exact known p b (by simpa using k) (d.symm.trans (even p.ok n a (e.resolve_right k)))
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

theorem seven (p : Valid F) (n : (F.filter Triple.helper).length ≤ 10) :
    7 ≤ (F.filter highOnly).length := by
  have := extra p
  have := rank p n
  omega

theorem visible47 (p : Valid F) (n : (F.filter Triple.helper).length ≤ 10) :
    47 ≤ (F.filter (fun g => !Triple.quiet (val g))).length := by
  have := Seventh.counts F
  have := fourteen p
  have := seven p n
  have := joint26 p
  omega

theorem visible45 (p : Valid F) :
    45 ≤ (F.filter (fun g => !Triple.quiet (val g))).length := by
  by_cases n : (F.filter Triple.helper).length ≤ 10
  · exact Nat.le_trans (by decide : 45 ≤ 47) (visible47 p n)
  have := Seventh.counts F
  have := fourteen p
  have := highFour p
  have := Triple.sixteen p
  have := Triple.extraCost F
  omega

theorem allVisible (p : Computes F) :
    45 ≤ (F.filter (fun g => !Triple.quiet (val g))).length ∧
    ((F.filter Triple.helper).length ≤ 10 →
     47 ≤ (F.filter (fun g => !Triple.quiet (val g))).length) := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs p.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (p.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have v : Valid G := ⟨h,c⟩
  have mono (f : Gate → Bool) : (G.filter f).length ≤ (F.filter f).length :=
    (s.filter f).length_le
  exact ⟨Nat.le_trans (visible45 v) (mono _),fun n =>
    Nat.le_trans (visible47 v (Nat.le_trans (mono _) n)) (mono _)⟩
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
