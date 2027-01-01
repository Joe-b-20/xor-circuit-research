import QuietRoutes
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
/-- All work touching stripes 1 or 2 can be separated from clean routes 5 and 6.
    No assumption on the route to stripe 7 is used. -/
private theorem auxType56 (p : Valid F) (cl : Clean F [5,6]) (k : g ∈ F) (b : aux2 g) :
    (val g ∈ stage F ∧ (Joint.used (stage F) 1 g ∨ Joint.used (stage F) 2 g)) ∨ g ∈ F.filter (spareGate F [5,6] 2) := by
  simp only [aux2,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at b
  obtain ⟨⟨q,y⟩,o⟩ := b
  by_cases a : val g ∈ stage F
  · left;refine ⟨a,?_⟩;simp [Joint.used,a];unfold in12 at y;bv_decide
  right
  apply List.mem_filter.mpr;refine ⟨k,decide_eq_true ?_⟩
  simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
  refine ⟨?_,by simp [q.1],by simp [Triple.stray,q.2],by simpa using o⟩
  rintro (j|⟨j,f,d⟩)
  · contradiction
  have t := Physical.inside p (by decide) cl k f d
  have t' : Lens.window j &&& in12 = 0 := by
    simp at f;rcases f with rfl|rfl <;> decide
  unfold seeAt at t;bv_decide

theorem visibleAux56 (p : Valid F) (cl : Clean F [5,6]) :
    (F.filter fun g => !Triple.quiet (val g)).length + 26 + (F.filter aux2).length +
    (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  let K := fun g => (primary (col 2)).contains (val g)
  have inc : primary (col 2) ⊆ (F.filter K).map val := by
    intro x m
    obtain ⟨g,k,rfl⟩ := hasGate p m
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨k,List.contains_iff_mem.mpr m⟩)
  have cnt := subLen (show (primary (col 2)).Nodup by native_decide) inc
  rw [List.length_map,show (primary (col 2)).length = 4 by decide] at cnt
  have apart (g : Gate) (h : K g) : ¬Seventh.raw F g := by
    have t := List.contains_iff_mem.mp (show (primary (col 2)).contains (val g) from h)
    have q := List.all_eq_true.mp (show (primary (col 2)).all Triple.quiet by native_decide) _ t
    simp [Seventh.raw,q]
  have all (G : List Gate) : (G.filter K).length + (G.filter (Seventh.raw F)).length =
      (G.filter (fun g => K g || Seventh.raw F g)).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      have d := apart g
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  let W := fun g => K g || Seventh.raw F g
  let eligible := fun g => spareGate F [5,6] 2 g && aux2 g
  have c : Clean F [5,6] := fun i m => cl i ((by decide : [5,6] ⊆ [5,6]) m)
  have count : (F.filter aux2).length ≤ Joint.paid F 1 + Joint.paid F 2 + (F.filter eligible).length := by
    let B := F.filter (Joint.used (stage F) 1) ++ F.filter (Joint.used (stage F) 2) ++ F.filter eligible
    have sub : F.filter aux2 ⊆ B := by
      intro g m
      obtain ⟨k,b⟩ := List.mem_filter.mp m
      rcases auxType56 p cl k b with ⟨_,h|h⟩|h
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨k,h⟩))))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨k,h⟩))))
      exact List.mem_append.mpr (.inr (List.mem_filter.mpr
        ⟨k,Bool.and_eq_true_iff.mpr ⟨(List.mem_filter.mp h).2,b⟩⟩))
    simpa only [B,Joint.paid,List.length_append] using subLen ((gatesND p.fr).filter _) sub
  have sep (g : Gate) (_m : g ∈ F) (h : eligible g) : ¬ W g := by
    have b := (Bool.and_eq_true_iff.mp h).2
    simp only [aux2,Bool.and_eq_true,Bool.not_eq_true'] at b
    simpa [W,K,Seventh.raw,b.1.1] using b.2
  have joined (G : List Gate) (sub : G ⊆ F) :
      (G.filter (fun g => W g || eligible g)).length =
      (G.filter W).length + (G.filter (eligible)).length := by
    induction G with
    | nil => rfl
    | cons g G ih =>
      have d := sep g (sub List.mem_cons_self)
      have e := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have h := Physical.separate p (by decide) (by decide) c (fun g => W g || eligible g) (by
    intro g m u
    rcases Bool.or_eq_true_iff.mp u with u|u
    case inr =>
      have w := (Bool.and_eq_true_iff.mp u).1
      unfold spareGate at w
      have z := (of_decide_eq_true w).1
      rintro (a|⟨j,t,w⟩)
      · exact z (.inl a)
      exact z (.inr ⟨j,(by decide : [5,6] ⊆ [5,6]) t,w⟩)
    rcases Bool.or_eq_true_iff.mp u with v|v
    · exact noOther p (by decide) c m (by decide : 2 ∈ positions) (by decide) (List.contains_iff_mem.mp v)
    obtain ⟨v,n⟩ := Bool.and_eq_true_iff.mp v
    rintro (a|⟨j,t,w⟩)
    · simp [a] at n
    have e := Physical.inside p (by decide) c m t w
    have a : Lens.window j &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by
      simp at t;rcases t with rfl|rfl <;> decide
    unfold seeAt at e
    simp [Triple.quiet,act,Triple.high] at v
    bv_decide)
  rw [joined F (List.Subset.refl _)] at h
  unfold W at h
  rw [←all] at h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  have := Seventh.price F F
  obtain ⟨d,P,_,e,v,_,_,w⟩ := regionMinimum p
  have a := Bundle.Stage.tail56 v
  have y := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at a
  have x5 := w 5 (by decide)
  have x6 := w 6 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at x5 x6
  unfold Joint.paid at *
  omega

private def imageList (F : List Gate) (e : Gate) :=
  ((F.filter aux2).erase e).map (fun g => image (val g))

private theorem auxMem (k : g ∈ F) (r : Triple.quiet (val g)) (e : image (val g) ≠ 0)
    (z : val g ∉ primary (col 2)) : g ∈ F.filter aux2 := by
  have n : val g &&& in12 ≠ 0 := by
    unfold image nib at e
    unfold in12 stripe
    bv_decide
  exact List.mem_filter.mpr ⟨k,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨r,bne_iff_ne.mpr n⟩,by simpa using z⟩⟩

/-- A single collision in the second block gives at most one arbitrary
    seed in the induced quiet two-stripe computation. -/
private theorem freeExitAux (p : Valid F) (d : Trail.Spot)
    (w : ∀ t b, b ∈ collide F 2 t → b = d)
    (e₀ : Gate) (choice : d.2 = e₀ ∨
      (4 ∉ Exterior.boundary F ∧ d.2 ∉ F.filter aux2)) :
    letI : MC.Gift.Seed := ⟨image (val e₀)⟩
    ∀ t ∈ MC.Gift.targets, MC.Gift.Reach (imageList F e₀) t := by
  letI : MC.Gift.Seed := ⟨image (val e₀)⟩
  have seed : MC.Gift.Reach (imageList F e₀) (image (val e₀)) := by
    apply MC.Gift.Reach.base
    by_cases a : image (val e₀) = 0
    · rw [a];exact List.mem_cons_self
    have u : MC.Gift.gift = image (val e₀) := if_neg a
    exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl u.symm))
  have goal : (primary (col 2)).map image = MC.Gift.targets := by native_decide
  intro t u
  rw [←goal] at u
  obtain ⟨x,l,rfl⟩ := List.mem_map.mp u
  have Q : ∀ y ∈ wires F, usedAt F 2 y → Triple.quiet y → MC.Gift.Reach (imageList F e₀) (image y) := by
    intro y m
    apply ancestors (P := fun x => usedAt F 2 x → Triple.quiet x → MC.Gift.Reach (imageList F e₀) (image x)) p.ok.1 _ _ m
    · intro a i _ _ _
      have tab : inputs.map image ⊆ [(0 : BitVec 8),1,2,4,8,16,32,64,128] := by native_decide
      apply MC.Gift.Reach.base
      rcases List.mem_cons.mp (tab (List.mem_map.mpr ⟨a,i,rfl⟩)) with e|b
      · rw [e];exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)
    intro g h left right used q
    have eq : image (val g) = image g.1 ^^^ image g.2 := by
      unfold image val;rw [nibXor,nibXor,BitVec.xor_append]
    by_cases z : image (val g) = 0
    · rw [z];exact .base List.mem_cons_self
    by_cases eqSeed : g = e₀
    · rw [eqSeed];exact seed
    obtain ⟨e,f⟩ := p.closed _ h _ (by decide : 2 ∈ positions) used
    have same : Triple.quiet g.1 = Triple.quiet g.2 := by
      apply Bool.eq_iff_iff.mpr
      simp only [Triple.quiet,act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q ⊢
      unfold val at q;bv_decide
    by_cases a : Triple.quiet g.1
    · rw [eq];apply MC.Gift.Reach.step (left e a) (right f (same.symm.trans a))
      rw [←eq,←goal]
      by_cases o : val g ∈ primary (col 2)
      · exact .inl (List.mem_map.mpr ⟨_,o,rfl⟩)
      exact .inr (List.mem_map_of_mem ((List.mem_erase_of_ne eqSeed).mpr (auxMem h q z o)))
    have wt : Lens.window 2 = 0x06060606 := by decide
    have nx : ∀ y, Triple.quiet y ≠ true → seeAt 2 y ≠ y := by
      intro k v b;apply v
      unfold seeAt at b;rw [wt] at b
      simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',act,bne_eq_false_iff_eq,beq_iff_eq];unfold Triple.high stripe;bv_decide
    have off (y : Mask) (s : y ∈ stage F) (n : Triple.quiet y ≠ true) : seeAt 2 y = 0 :=
      Classical.byContradiction fun j => nx _ n (Lens.intact (by decide) ((stageInfo p.fr).2.2.1 _ s) j)
    have ns : val g ∉ stage F := by
      intro m
      obtain ⟨r,t⟩ := (stageInfo p.fr).2.2.2.1 g h m
      have b := off _ r a
      have z' := off _ t (fun l => a (same.trans l))
      unfold seeAt at b z';rw [wt] at b z'
      unfold image nib val at z; bv_decide
    have mk := charged (g:=g) (by decide : 2 ∈ positions) used ns
    rw [place,if_neg (by simp [show ¬dropHigh 2 by decide])] at mk
    let U := stripe 0 ||| stripe 3 ||| stripe 7
    have nz : g.1 &&& U ≠ 0 := by
      intro m;apply a;unfold U at m
      simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',act,bne_eq_false_iff_eq,beq_iff_eq];unfold Triple.high;bv_decide
    obtain ⟨r,b⟩ := Trail.bitOf nz
    have v : val g &&& U = 0 := by
      simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',act,bne_eq_false_iff_eq,beq_iff_eq] at q
      unfold Triple.high at q;unfold U;bv_decide
    have j : Lens.window 2 &&& U = 0 := by unfold U;decide
    have k : g.2 &&& U = g.1 &&& U := by unfold val at v;bv_decide
    have d2 : (g.2 &&& U).getLsbD r := by rw [k];exact b
    have l : awayAt 2 r := by
      have v := congrArg (fun x : Mask => x.getLsbD r) j
      simp only [BitVec.getLsbD_and,Bool.and_eq_true] at b
      simpa [b.2,awayAt] using v
    have m : (2,g) ∈ collide F 2 r := List.mem_filter.mpr
      ⟨localMem.mpr ⟨h,mk,show block 2 = 2 by decide,l⟩, by
        simp only [BitVec.getLsbD_and,Bool.and_eq_true] at b d2
        exact Bool.and_eq_true_iff.mpr ⟨b.1,d2.1⟩⟩
    have k := w _ _ m
    have dg : d.2 = g := by rw [←k]
    exfalso
    rcases choice with eq|⟨quiet,other⟩
    · exact eqSeed (dg.symm.trans eq)
    rw [dg] at other
    exact other (auxMem h q z (fun o => quiet (Exterior.exit2 p.ok h o (.inl a))))
  exact Q _ (p.ok.2 _ (RankEdit.over 2 (by decide) l)) (Routes.selected l)
    (List.all_eq_true.mp (by native_decide : (primary (col 2)).all Triple.quiet) _ l)
/-- With at most one collision, the ordinary four-helper bound applies.
    If no output can use visible cancellation, the seed can itself be
    removed from the helpers before applying the bound. -/
theorem noBranchPrice (p : Routes.Valid F)
    (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    4 ≤ (F.filter aux2).length ∧
    (4 ∉ Exterior.boundary F → 5 ≤ (F.filter aux2).length) := by
  have h : ¬(¬Single F (atBlock 2) ∨ Forked F 2) := fun q =>
    z (List.mem_filter.mpr ⟨m,decide_eq_true q⟩)
  obtain ⟨T,i,a,j,b,q⟩ : Single F (atBlock 2) := Classical.byContradiction fun n => h (.inl n)
  obtain ⟨d,_,_,_,_,_,_,_,w⟩ := singleExit p q (fun n => h (.inr n))
  have raw (e₀ : Gate) (choice : d.2 = e₀ ∨
      (4 ∉ Exterior.boundary F ∧ d.2 ∉ F.filter aux2)) :
      4 ≤ ((F.filter aux2).erase e₀).length := by
    letI : MC.Gift.Seed := ⟨image (val e₀)⟩
    simpa only [imageList,List.length_map] using MC.Gift.lower (freeExitAux p d w e₀ choice)
  have first := raw d.2 (.inl rfl)
  have bound := Nat.le_trans first List.length_erase_le
  refine ⟨bound,?_⟩
  intro no
  by_cases k : d.2 ∈ F.filter aux2
  · rw [List.length_erase_of_mem k] at first
    omega
  obtain ⟨e,r⟩ := List.exists_mem_of_length_pos (show 0 < (F.filter aux2).length by omega)
  have a := raw e (.inr ⟨no,k⟩)
  rw [List.length_erase_of_mem r] at a
  omega

theorem unbranched51 (p : Valid F) (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    51 + Exterior.over F + Exterior.shortCost (Exterior.captured F Exterior.shortRows).length ≤
      Exterior.visible F + (F.filter aux2).length := by
  have a := (Exterior.overPrice46 p.ok).2
  obtain ⟨b,c⟩ := noBranchPrice p m z
  split at a
  · omega
  next v =>
    have := c (fun h => v (List.contains_iff_mem.mpr h))
    omega

theorem noBranch56 (p : Valid F) (c : Clean F [5,6])
    (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    77 + Exterior.over F + Exterior.shortCost (Exterior.captured F Exterior.shortRows).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  have n := visibleAux56 p c
  have u := unbranched51 p m z
  unfold Exterior.visible at u
  omega

theorem forcedBranch (ok : Computes F) (l : F.length ≤ 76) (c : Clean F [5,6]) :
    2 ∈ branchBlocks F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have n : 2 ∈ affected F := (QuietRoutes.required ok l).resolve_right (fun t =>
    c 5 (by decide) (of_decide_eq_true (List.mem_filter.mp t.1).2))
  apply Classical.byContradiction;intro z
  have := noBranch56 p c n z
  omega

theorem affectedAt96 (ok : Computes F) (l : F.length ≤ 76) (r : routedCost F = 96) :
    (affected F).length = 4 ∧ (branchBlocks F).length = 0 ∧ Saturated F ∧
    ((2 ∈ affected F ∧ (5 ∈ affected F ∨ 6 ∈ affected F)) ∨
      (5 ∈ affected F ∧ 6 ∈ affected F)) := by
  obtain ⟨a,b,s⟩ := QuietRoutes.fourAt96 ok l r
  refine ⟨a,b,s,?_⟩
  rcases QuietRoutes.required ok l with n|n
  · left;refine ⟨n,?_⟩
    apply Classical.byContradiction;intro y
    have c : Clean F [5,6] := cleanOf F (by decide) (List.Subset.refl _) (by
      intro j m;simp at m;rcases m with rfl|rfl
      · exact fun h => y (.inl h)
      exact fun h => y (.inr h))
    have := forcedBranch ok l c
    rw [List.eq_nil_of_length_eq_zero b] at this
    contradiction
  exact .inr n

#print axioms affectedAt96
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
