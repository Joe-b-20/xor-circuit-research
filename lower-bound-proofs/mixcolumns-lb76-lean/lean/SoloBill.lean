import Solo
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
noncomputable section
variable {F G : List Gate} {g : Gate}

def loc6 (g : Gate) := extra true g && (seeAt 6 (val g) == val g)
def foreign6 (g : Gate) :=
  Triple.quiet (val g) && Physical.active 6 g && !Physical.active 4 g && seeAt 6 (val g) != val g

def quiet46 (g : Gate) :=
  Triple.quiet (val g) && (Physical.active 4 g || Physical.active 6 g)
private def claim46 (F : List Gate) (g : Gate) :=
  Seventh.raw F g || (quiet46 g && !(stage F).contains (val g))

private theorem count46 (F G : List Gate) :
    (G.filter (Seventh.raw F)).length + (G.filter quiet46).length ≤
      (G.filter (claim46 F)).length + (G.filter (Joint.used (stage F) 4)).length +
        (G.filter (Joint.used (stage F) 6)).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have d : Seventh.raw F g → quiet46 g → False := by
      simp [Seventh.raw,quiet46]
      grind
    have e : Seventh.raw F g ∨ quiet46 g → claim46 F g ∨
        Joint.used (stage F) 4 g ∨ Joint.used (stage F) 6 g := by
      rintro (a|a)
      · exact .inl (Bool.or_eq_true_iff.mpr (.inl a))
      by_cases w : (stage F).contains (val g)
      · right
        rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).2 with k|k
        · exact .inl (Bool.and_eq_true_iff.mpr ⟨w,k⟩)
        exact .inr (Bool.and_eq_true_iff.mpr ⟨w,k⟩)
      exact .inl (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨a,by simpa using w⟩)))
    simp only [List.filter_cons]
    grind only [List.length_cons]

private theorem outside46 (p : Valid F) (c : Clean F [2]) (m : g ∈ F)
    (a : claim46 F g) : ¬Taken F [2] g := by
  have n : val g ∉ stage F := by
    intro n
    simp [claim46,Seventh.raw,n] at a
  rintro (v|⟨i,b,u⟩)
  · exact n v
  have e := Physical.inside p (by decide) c m b u
  have off : Lens.window i &&& (stripe 0 ||| stripe 3 ||| stripe 7 ||| stripe 4 ||| stripe 6) = 0 := by
    rw [List.mem_singleton.mp b];decide
  unfold seeAt at e
  rcases Bool.or_eq_true_iff.mp a with y|y
  · have z : Triple.quiet (val g) = false := by simpa using (Bool.and_eq_true_iff.mp y).1
    simp [Triple.quiet,Triple.act,Triple.high] at z
    bv_decide
  have z := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp y).1).2
  simp only [Physical.active,Bool.or_eq_true,bne_iff_ne] at z
  bv_decide

private theorem linkTwo (p : Valid F) :
    12 ≤ Bundle.size (plan F) 2 + Joint.paid F 2 + Joint.paid F 1 := by
  have v := validPlan p
  have b := (Bundle.Stage.linkCost v (i:=2) (by decide)).2.1
  have q : Bundle.Stage.gain (plan F) (prev 2) ≤ Joint.paid F 1 :=
    (Bundle.Stage.charge v (i:=prev 2) (by decide)).1
  rw [Bundle.Stage.blockCost,if_neg (by decide),if_neg (by decide)] at b
  exact Nat.le_trans b (Nat.add_le_add_left q _)

/-- The stage bill for stripe 5 survives the separation because quiet
claims here touch stripe 4 or stripe 6. -/
private theorem clean2Total (p : Valid F) (c : Clean F [2]) :
    12 + Exterior.visible F + Joint.paid F 5 + (F.filter quiet46).length ≤ F.length := by
  have a := Physical.separate p (by decide) (by decide) c (claim46 F)
    (fun _ m => outside46 p c m)
  have b := planSize F [2]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at a b
  have t := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at t
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at t
  have d := count46 F F
  have u := Seventh.price F F
  have v := linkTwo p
  unfold Exterior.visible
  unfold Joint.paid at *
  omega

private theorem join46 (F : List Gate) {P Q S : Gate → Bool}
    (p : ∀ g, P g → S g) (q : ∀ g, Q g → S g) (d : ∀ g, P g → Q g → False) :
    (F.filter P).length + (F.filter Q).length ≤ (F.filter S).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have u := p g
    have v := q g
    have z := d g
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    cases h : P g <;> cases k : Q g <;> cases l : S g <;>
      simp [h,k,l] at u v z ⊢ <;> omega

private def output46 (h : Bool) (g : Gate) := (rows h).contains (val g)

private theorem four46 (p : Valid F) (h : Bool) : 4 ≤ (F.filter (output46 h)).length := by
  have sub : rows h ⊆ (F.filter (output46 h)).map val := by
    intro x m
    have gate : ∃ g ∈ F, val g = x := by
      cases h
      · exact Fifth.hasGate p m
      exact Six.hasGate p m
    obtain ⟨g,mg,rfl⟩ := gate
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mg,List.contains_iff_mem.mpr m⟩)
  have a := subLen (show (rows h).Nodup by cases h <;> native_decide) sub
  rw [List.length_map,show (rows h).length = 4 by cases h <;> decide] at a
  exact a

private def quiet6Only (g : Gate) := relevant true g && !Physical.active 4 g
private def extras6 (g : Gate) := quiet6Only g && !output46 true g

theorem rows46 (p : Valid F) :
    8 + (F.filter (extra false)).length + (F.filter loc6).length +
    (F.filter foreign6).length ≤ (F.filter quiet46).length := by
  have a := four46 p false
  have b := four46 p true
  have left (g : Gate) (m : output46 false g) : relevant false g := by
    have tab : (rows false).all fun y => Triple.quiet y && y &&& stripe 4 != 0 := by native_decide
    exact List.all_eq_true.mp tab _ (List.contains_iff_mem.mp m)
  have right (g : Gate) (m : output46 true g) :
      quiet6Only g ∧ seeAt 6 (val g) = val g := by
    have tab : (rows true).all fun y => (Triple.quiet y && y &&& stripe 6 != 0) &&
        !(y &&& stripe 4 != 0) && seeAt 6 y == y := by native_decide
    obtain ⟨k,e⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab _ (List.contains_iff_mem.mp m))
    exact ⟨k,beq_iff_eq.mp e⟩
  have hi (g : Gate) (m : loc6 g) : extras6 g := by
    obtain ⟨u,e⟩ := Bool.and_eq_true_iff.mp m
    have h := beq_iff_eq.mp e
    have v : Lens.window 6 &&& stripe 4 = 0 := by decide
    have k : ¬Physical.active 4 g := by
      unfold seeAt at h
      simp only [Physical.active,bne_iff_ne]
      bv_decide
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp u).1,by simpa using k⟩,(Bool.and_eq_true_iff.mp u).2⟩
  have off (g : Gate) (m : foreign6 g) : extras6 g := by
    obtain ⟨u,e⟩ := Bool.and_eq_true_iff.mp m
    have k : ¬output46 true g := fun v => bne_iff_ne.mp e (right g v).2
    exact Bool.and_eq_true_iff.mpr ⟨u,by simpa using k⟩
  have yl := join46 F (P:=output46 false) (Q:=extra false) left
    (fun _ u => (Bool.and_eq_true_iff.mp u).1) (by intro g m u;unfold output46 at m;simp only [extra,m,Bool.not_true,Bool.and_false] at u;contradiction)
  have yr := join46 F (P:=output46 true) (Q:=extras6) (fun _ m => (right _ m).1)
    (fun _ u => (Bool.and_eq_true_iff.mp u).1)
    (by intro g m u;simp [extras6,m] at u)
  have x := join46 F hi off (by intro g m u;simp [loc6] at m;simp [foreign6,m.2] at u)
  have y := join46 F (P:=relevant false) (Q:=quiet6Only) (S:=quiet46)
    (fun g u => Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp u).1,
      Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mp u).2)⟩)
    (fun g u => Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp u).1).1,
       Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp u).1).2)⟩)
    (by intro g u v;have w : Physical.active 4 g := (Bool.and_eq_true_iff.mp u).2
        simp [quiet6Only,w] at v)
  omega

theorem clean2BillCount (p : Valid F) (c : Clean F [2]) :
    20 + Exterior.visible F + Joint.paid F 5 + (F.filter (extra false)).length +
      (F.filter loc6).length + (F.filter foreign6).length ≤ F.length := by
  have := clean2Total p c
  have := rows46 p
  omega

theorem clean2Bill (p : Valid F) (c : Clean F [2]) :
    20 + Exterior.visible F + Joint.paid F 5 + (F.filter (extra false)).length +
      (F.filter loc6).length ≤ F.length := by
  have := clean2BillCount p c
  omega

theorem clean2BillExtra (p : Valid F) (c : Clean F [2]) (m : g ∈ F)
    (q : Triple.quiet (val g)) (a : Physical.active 6 g) (d : ¬Physical.active 4 g)
    (n : seeAt 6 (val g) ≠ val g) :
    20 + Exterior.visible F + Joint.paid F 5 + (F.filter (extra false)).length +
      (F.filter loc6).length + 1 ≤ F.length := by
  have hit : g ∈ F.filter foreign6 := List.mem_filter.mpr ⟨m,by simp [foreign6,q,a,d,n]⟩
  have := List.length_pos_of_mem hit
  have := clean2BillCount p c
  omega
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
