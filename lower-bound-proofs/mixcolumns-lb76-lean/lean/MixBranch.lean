import BranchBill
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
variable {F G : List Gate} {g d : Gate} {x y z : Mask} {i : Nat}

/-- A quiet helper spanning both the second and short windows. -/
def mixed (F : List Gate) (g : Gate) :=
  outside F g && ((val g &&& (stripe 1 ||| stripe 2)) != 0)

private def unstagedTwo (F : List Gate) (g : Gate) :=
  pure2 g && !(stage F).contains (val g)

private theorem fromStage (p : Valid F) (a : i = 1 ∨ i = 2) (u : Joint.used (stage F) i g) :
    pure2 g ∧ val g &&& stripe i = val g ∧ val g &&& stripe i ≠ 0 ∧
    (stage F).contains (val g) := by
  obtain ⟨s,b⟩ := Bool.and_eq_true_iff.mp u
  have h := List.contains_iff_mem.mp s
  have n := bne_iff_ne.mp b
  have pos : i ∈ positions := by rcases a with rfl|rfl <;> decide
  have nz : nib i (val g) ≠ 0 := fun q => n (by
    rw [MC.Cut.extract _ pos (val g) 0 (q.trans (nib0 i).symm)];simp)
  have e : val g &&& stripe i = val g := (stageInfo p.fr).2.2.1 _ h i pos nz
  refine ⟨?_,e,n,s⟩
  have off : val g ∉ primary (col 2) := by
    intro t
    have tab : (primary (col 2)).all (fun x => x &&& stripe i != x) := by
      rcases a with rfl|rfl <;> native_decide
    exact bne_iff_ne.mp (List.all_eq_true.mp tab _ t) e
  simp [pure2,TwoHoles.aux2,off,Triple.quiet,Triple.act,Triple.high,TwoHoles.in12,seeAt]
  rw [show Lens.window 2 = stripe 1 ||| stripe 2 by decide]
  rcases a with rfl|rfl <;> unfold stripe at e n ⊢ <;> bv_decide

private theorem lowCount (p : Valid F) (G : List Gate) :
    (G.filter (Joint.used (stage F) 1)).length +
    (G.filter (Joint.used (stage F) 2)).length +
    (G.filter (unstagedTwo F)).length ≤ (G.filter pure2).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have a := fromStage (g:=g) p (i:=1) (.inl rfl)
    have b := fromStage (g:=g) p (i:=2) (.inr rfl)
    have c : Joint.used (stage F) 1 g → Joint.used (stage F) 2 g → False := by
      intro u v
      have t := (a u).2.1
      have n := (b v).2.2.1
      unfold stripe at t n
      bv_decide
    have z : unstagedTwo F g → pure2 g ∧ (stage F).contains (val g) = false := by
      simp [unstagedTwo]
    simp only [List.filter_cons]
    grind only [List.length_cons]

private def readySecond (d : Dict) := (primary (col 2)).filter fun x =>
  decide (inside (nib 2 x) d)

private theorem twoTriples : ∀ d : Dict, MC.Cut.cost d ≤ 3 → (readySecond d).length ≤ 2 := by
  native_decide

private theorem rowMasks (h : x ∈ primary (col 2)) :
    x = 0x04040602 ∨ x = 0x04060204 ∨ x = 0x06020404 ∨ x = 0x02040406 := by
  rw [show primary (col 2) = ([0x04040602,0x04060204,0x06020404,0x02040406] : Word)
      by native_decide] at h
  simpa using h

private theorem localFacts (p : Valid F)
    (thin : ∀ g ∈ F, pure2 g → val g ∈ stage F)
    (w : x ∈ wires F) (q : seeAt 2 x = x) :
    x ∈ primary (col 2) ∨ x &&& stripe 2 = 0 ∨ (x &&& stripe 2 = x ∧ x ∈ stage F) := by
  by_cases m : x ∈ primary (col 2)
  · exact .inl m
  by_cases n : x &&& stripe 2 = 0
  · exact .inr (.inl n)
  have t : x ∈ stage F := by
    rcases List.mem_append.mp w with u|u
    · obtain ⟨g,k,rfl⟩ := List.mem_map.mp u
      apply thin g k
      simp [pure2,TwoHoles.aux2,q,m,Triple.quiet,Triple.act,Triple.high,TwoHoles.in12]
      rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at q
      unfold stripe at q n ⊢
      bv_decide
    exact (stageInfo p.fr).1 u
  have nz : nib 2 x ≠ 0 := by unfold nib;unfold stripe at n;bv_decide
  exact .inr (.inr ⟨(stageInfo p.fr).2.2.1 x t 2 (by decide) nz,t⟩)

private theorem localReady (p : Valid F)
    (thin : ∀ g ∈ F, pure2 g → val g ∈ stage F)
    (u : g ∈ F) (m : val g ∈ primary (col 2))
    (l : seeAt 2 g.1 = g.1) (r : seeAt 2 g.2 = g.2) :
    val g ∈ readySecond (MC.Cut.book 2 (stage F)) := by
  obtain ⟨left,right⟩ := Flow.parents p u
  obtain ⟨a,b⟩ := Core.Trim.stampEarly p.ok.1 p.fr u
  have x : g.1 ≠ val g := fun w => Nat.lt_irrefl _ (w ▸ a)
  have y : g.2 ≠ val g := fun w => Nat.lt_irrefl _ (w ▸ b)
  have i := (localFacts p thin left l).imp_left rowMasks
  have j := (localFacts p thin right r).imp_left rowMasks
  have h := rowMasks m
  have t : val g &&& stripe 2 ∈ stage F := by
    have t1 := i.imp_right (fun w => w.imp_right And.left)
    have t2 := j.imp_right (fun w => w.imp_right And.left)
    have eq : val g &&& stripe 2 = g.1 ∨ val g &&& stripe 2 = g.2 := by
      unfold stripe at t1 t2 ⊢
      unfold val at h x y ⊢
      bv_decide
    have w : val g &&& stripe 2 ∈ wires F := eq.elim (fun e => e.symm ▸ left) (fun e => e.symm ▸ right)
    have tab : (primary (col 2)).all (fun u => decide (u &&& stripe 2 ∉ primary (col 2)) &&
      u &&& stripe 2 != 0 && seeAt 2 (u &&& stripe 2) == (u &&& stripe 2)) := by native_decide
    have facts := List.all_eq_true.mp tab _ m
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at facts
    have z := (localFacts p thin w facts.2).resolve_left facts.1.1
    exact (z.resolve_left (by have := facts.1.2; bv_decide)).2
  have eq : nib 2 (val g &&& stripe 2) = nib 2 (val g) := by unfold nib stripe; bv_decide
  have w := booked 2 t
  rw [eq] at w
  exact List.mem_filter.mpr ⟨m,decide_eq_true w⟩

private theorem mixedWire (p : Valid F) (w : x ∈ wires F) (q : Triple.quiet x)
    (ne : seeAt 2 x ≠ x) (nz : seeAt 2 x ≠ 0) :
    ∃ g ∈ F.filter (mixed F), val g = x := by
  have a : x &&& (stripe 1 ||| stripe 2) ≠ 0 := by
    rwa [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at nz
  have c : x &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
    rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at ne
    simp [Triple.quiet,Triple.act,Triple.high,stripe] at q
    unfold stripe at ne ⊢
    bv_decide
  have n : x ∉ stage F := by
    intro h
    have pc := (stageInfo p.fr).2.2.1 x h
    have one := pc 1 (by decide)
    have two := pc 2 (by decide)
    unfold nib localTo stripe at one two
    unfold stripe at a c
    bv_decide
  have r : x ∉ Exterior.shortRows := by
    intro h
    have tab : Exterior.shortRows.all (fun u => u &&& (stripe 1 ||| stripe 2) == 0) := by native_decide
    exact a (beq_iff_eq.mp (List.all_eq_true.mp tab _ h))
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((List.mem_append.mp w).resolve_right (fun u => n ((stageInfo p.fr).1 u)))
  exact ⟨g,List.mem_filter.mpr ⟨m,by simp [mixed,outside,n,r,q];exact ⟨c,a⟩⟩,rfl⟩

private theorem outsider (p : Valid F) (b : 4 ∉ Exterior.boundary F)
    (only : ∀ h ∈ F.filter (mixed F), h = d)
    (u : g ∈ F) (m : val g ∈ primary (col 2))
    (e : ¬(seeAt 2 g.1 = g.1 ∧ seeAt 2 g.2 = g.2)) :
    val g = seeAt 2 (val d) := by
  have q := not_or.mp (fun v => b (Exterior.exit2 p.ok u m v))
  have tab : (primary (col 2)).all fun x => seeAt 2 x == x && x != 0 := by native_decide
  have w := List.all_eq_true.mp tab _ m
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at w
  have aux (x : Mask) (a : x ∈ wires F) (c : Triple.quiet x) (ne : seeAt 2 x ≠ x) :
      seeAt 2 x = 0 ∨ x = val d := by
    by_cases z : seeAt 2 x = 0
    · exact .inl z
    obtain ⟨h,k,rfl⟩ := mixedWire p a c ne z
    exact .inr (congrArg val (only h k))
  obtain ⟨l,r⟩ := Flow.parents p u
  have left := aux g.1 l (Classical.byContradiction q.1) (by simp only [seeAt,val] at e w ⊢; bv_decide)
  have right := aux g.2 r (Classical.byContradiction q.2) (by simp only [seeAt,val] at e w ⊢; bv_decide)
  unfold seeAt val at left right w ⊢
  bv_decide

private theorem oneGate (L : List Gate) (h : L.length < 2) : ∃ d : Gate, ∀ g ∈ L, g = d := by
  match L with
  | [] => exact ⟨(0,0),by simp⟩
  | [d] => exact ⟨d,by simp⟩
  | _::_::_ => simp at h;omega

/-- When all six quiet helpers in the second window have already been
    paid for in the stage, at most two rows can be local. Without a
    boundary contribution the other rows require distinct mixed helpers. -/
theorem mixedTwice (p : Valid F) (b : 4 ∉ Exterior.boundary F)
    (a : 3 ≤ Joint.paid F 1) (d : 3 ≤ Joint.paid F 2) (n : (F.filter pure2).length ≤ 6) :
    2 ≤ (F.filter (mixed F)).length := by
  have bill : Joint.paid F 1 + Joint.paid F 2 + (F.filter (unstagedTwo F)).length ≤
      (F.filter pure2).length := lowCount p F
  have thin : ∀ g ∈ F, pure2 g → val g ∈ stage F := by
    intro g k v
    apply Classical.byContradiction
    intro t
    have m : g ∈ F.filter (unstagedTwo F) := List.mem_filter.mpr ⟨k,by simp [unstagedTwo,t,v]⟩
    have := List.length_pos_of_mem m
    omega
  have lim := twoTriples (MC.Cut.book 2 (stage F)) (Nat.le_trans
    (Bundle.entryPrice p.fr (i:=2) (by decide)) (by omega))
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨z,h⟩ := oneGate _ small
  have sub : primary (col 2) ⊆ seeAt 2 (val z) :: readySecond (MC.Cut.book 2 (stage F)) := by
    intro x m
    obtain ⟨g,u,rfl⟩ := TwoHoles.hasGate p m
    by_cases e : seeAt 2 g.1 = g.1 ∧ seeAt 2 g.2 = g.2
    · exact List.mem_cons_of_mem _ (localReady p thin u m e.1 e.2)
    exact List.mem_cons.mpr (.inl (outsider p b h u m e))
  have count := subLen (show (primary (col 2)).Nodup by native_decide) sub
  rw [show (primary (col 2)).length = 4 by decide,List.length_cons] at count
  omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
