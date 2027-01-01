import PlanAt88
import SoloBill
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate} {g : Gate}

def pure2 (g : Gate) := TwoHoles.aux2 g && (seeAt 2 (val g) == val g)

theorem twoLocalExit (p : Valid F) (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    ∃ d : Gate, ∀ g ∈ F, usedAt F 2 (val g) → seeAt 2 (val g) = val g →
      (seeAt 2 g.1 ≠ g.1 ∨ seeAt 2 g.2 ≠ g.2) → g = d := by
  obtain ⟨d,w⟩ := uniqueByMask256 p 2 (by decide) m z (~~~(Lens.window 2))
    (by bv_decide) (by native_decide)
  refine ⟨d,?_⟩
  intro g mg use t a
  unfold seeAt at t a
  exact (w g mg use (by bv_decide) (by bv_decide)).1

def twoSet (g : Gate) :=
  (Triple.quiet (val g) && val g &&& TwoHoles.in12 != 0) && seeAt 2 (val g) == val g

private def pairSet (h : Bool) (g : Gate) := twoSet g || relevant h g
private def claim (F : List Gate) (h : Bool) (g : Gate) :=
  Seventh.raw F g || (pairSet h g && !(stage F).contains (val g))

private theorem join (F : List Gate) {P Q S : Gate → Bool}
    (p : ∀ g, P g → S g) (q : ∀ g, Q g → S g) (d : ∀ g, P g → Q g → False) :
    (F.filter P).length + (F.filter Q).length ≤ (F.filter S).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have u := p g
    have v := q g
    have z := d g
    simp only [List.filter_cons]
    cases h : P g <;> cases k : Q g <;> cases l : S g <;>
      simp [h,k,l] at u v z ⊢ <;> omega

private theorem four (F : List Gate) (L : List Mask)
    (k : ∀ x ∈ L, ∃ g ∈ F, val g = x) (nd : L.Nodup) (n : L.length = 4) :
    4 ≤ (F.filter fun g => L.contains (val g)).length := by
  have sub : L ⊆ (F.filter fun g => L.contains (val g)).map val := by
    intro x m
    obtain ⟨g,mg,rfl⟩ := k x m
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mg,List.contains_iff_mem.mpr m⟩)
  have := subLen nd sub
  rwa [n,List.length_map] at this

theorem twoRows (p : Valid F) :
    4 + (F.filter pure2).length ≤ (F.filter twoSet).length := by
  have a := four F (primary (col 2)) (fun _ m => TwoHoles.hasGate p m) (by native_decide) (by decide)
  have t := join F (P:=fun g => (primary (col 2)).contains (val g)) (Q:=pure2) (S:=twoSet)
    (by
      intro g m
      have tab : (primary (col 2)).all fun y =>
        (Triple.quiet y && y &&& TwoHoles.in12 != 0) && seeAt 2 y == y := by native_decide
      exact List.all_eq_true.mp tab _ (List.contains_iff_mem.mp m))
    (fun _ m => Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp m).1).1,(Bool.and_eq_true_iff.mp m).2⟩)
    (by intro g m u;simp [pure2,TwoHoles.aux2] at u;exact u.1.2 (List.contains_iff_mem.mp m))
  omega

private theorem pairRows (p : Valid F) (h : Bool) :
    8 + (F.filter pure2).length + (F.filter (extra h)).length ≤ (F.filter (pairSet h)).length := by
  have t := twoRows p
  have b := four F (rows h) (by
    intro x m
    cases h
    · exact Fifth.hasGate p m
    exact Six.hasGate p m) (by cases h <;> native_decide) (by cases h <;> decide)
  have u := join F (P:=fun g => (rows h).contains (val g)) (Q:=extra h) (S:=relevant h)
    (by
      intro g m
      have tab : (rows h).all fun y => Triple.quiet y && y &&& stripe (side h) != 0 := by
        cases h <;> native_decide
      exact List.all_eq_true.mp tab _ (List.contains_iff_mem.mp m))
    (fun _ m => (Bool.and_eq_true_iff.mp m).1)
    (by intro g m u;simp [extra] at u;exact u.2 (List.contains_iff_mem.mp m))
  have v := join F (P:=twoSet) (Q:=relevant h) (S:=pairSet h)
    (fun _ m => Bool.or_eq_true_iff.mpr (.inl m)) (fun _ m => Bool.or_eq_true_iff.mpr (.inr m))
    (by
      intro g y z
      have t : seeAt 2 (val g) = val g := beq_iff_eq.mp (Bool.and_eq_true_iff.mp y).2
      have e : val g &&& stripe (side h) ≠ 0 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp z).2
      have : Lens.window 2 &&& stripe (side h) = 0 := by cases h <;> decide
      unfold seeAt at t
      bv_decide)
  omega

private theorem count (F G : List Gate) (h : Bool) :
    (G.filter (Seventh.raw F)).length + (G.filter (pairSet h)).length ≤
      (G.filter (claim F h)).length + (G.filter (Joint.used (stage F) 1)).length +
      (G.filter (Joint.used (stage F) 2)).length +
      (G.filter (Joint.used (stage F) (side h))).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have d : Seventh.raw F g → pairSet h g → False := by
      simp [Seventh.raw,pairSet,twoSet,relevant]
      grind
    have e : Seventh.raw F g ∨ pairSet h g → claim F h g ∨
        Joint.used (stage F) 1 g ∨ Joint.used (stage F) 2 g ∨ Joint.used (stage F) (side h) g := by
      rintro (a|a)
      · exact .inl (Bool.or_eq_true_iff.mpr (.inl a))
      by_cases w : (stage F).contains (val g)
      · right
        rcases Bool.or_eq_true_iff.mp a with k|k
        · have n : val g &&& TwoHoles.in12 ≠ 0 :=
            bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).2
          have both : Physical.active 1 g ∨ Physical.active 2 g := by
            simp only [Physical.active,bne_iff_ne]
            unfold TwoHoles.in12 at n
            bv_decide
          exact both.elim (fun v => .inl (Bool.and_eq_true_iff.mpr ⟨w,v⟩))
            (fun v => .inr (.inl (Bool.and_eq_true_iff.mpr ⟨w,v⟩)))
        exact .inr (.inr (Bool.and_eq_true_iff.mpr ⟨w,(Bool.and_eq_true_iff.mp k).2⟩))
      exact .inl (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨a,by simpa using w⟩)))
    simp only [List.filter_cons]
    grind only [List.length_cons]

private theorem outside (p : Valid F) (h : Bool) (c : Clean F [clean h]) (m : g ∈ F)
    (a : claim F h g) : ¬Taken F [clean h] g := by
  have n : val g ∉ stage F := by
    intro n
    simp [claim,Seventh.raw,n] at a
  rintro (v|⟨i,b,u⟩)
  · exact n v
  have e := Physical.inside p (by cases h <;> decide) c m b u
  have off : Lens.window i &&& (stripe 0 ||| stripe 3 ||| stripe 7 ||| TwoHoles.in12 ||| stripe (side h)) = 0 := by
    rw [List.mem_singleton.mp b];cases h <;> decide
  unfold seeAt at e
  rcases Bool.or_eq_true_iff.mp a with y|y
  · have z : Triple.quiet (val g) = false := by simpa using (Bool.and_eq_true_iff.mp y).1
    simp [Triple.quiet,Triple.act,Triple.high] at z
    bv_decide
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp y).1 with k|k
  · have z : val g &&& TwoHoles.in12 ≠ 0 :=
      bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).2
    bv_decide
  have z : val g &&& stripe (side h) ≠ 0 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp k).2
  bv_decide

private theorem cleanLink (p : Valid F) (s : Plan88 F) (h : Bool) :
    13 ≤ Bundle.size (plan F) (clean h) + Joint.paid F (clean h) + Joint.paid F (prev (clean h)) := by
  have v := validPlan p
  have b := (Bundle.Stage.linkCost v (i:=clean h) (by cases h <;> decide)).2.1
  rw [Bundle.Stage.blockCost,if_neg (by cases h <;> decide),if_neg (by cases h <;> decide),
    Bundle.Stage.unitCost] at b
  have k : 2 ≤ Joint.paid F (prev (clean h)) := by
    obtain ⟨P,rfl,t,e⟩ := s
    obtain ⟨_,_,l4,l5,_⟩ := Bundle.Stage.paidFacts t (Nat.le_of_eq e)
    cases h
    · exact l5
    exact l4
  have a : Bundle.Stage.gain (plan F) (prev (clean h)) ≤
      Bundle.Stage.allowance (Joint.paid F (prev (clean h))) :=
    (Bundle.Stage.gainBound v (i:=prev (clean h)) (by cases h <;> decide)).1
  change 12 ≤ Bundle.size (plan F) (clean h) + Joint.paid F (clean h) +
    Bundle.Stage.gain (plan F) (prev (clean h)) at b
  unfold Bundle.Stage.allowance at a
  split at a <;> first | omega | split at a <;> omega

/-- The clean route costs thirteen gates including its two stage charges.
Its window misses both charged stripes for route two and the selected
unshared stripe of the remaining route. -/
theorem pairBill (p : Valid F) (s : Plan88 F) (h : Bool) (c : Clean F [clean h]) :
    21 + Exterior.visible F + (F.filter pure2).length + (F.filter (extra h)).length ≤ F.length := by
  have a := Physical.separate p (by cases h <;> decide) (by simp) c (claim F h)
    (fun _ m => outside p h c m)
  have b := planSize F [clean h]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at a b
  have t := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at t
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at t
  have d := count F F h
  have u := Seventh.price F F
  have v := cleanLink p s h
  have w := pairRows p h
  unfold Exterior.visible
  unfold Joint.paid at *
  cases h
  · rw [show side false = 4 by decide] at d
    rw [show clean false = 6 by decide,show prev 6 = 5 by decide] at v
    rw [show clean false = 6 by decide] at a b
    omega
  rw [show side true = 6 by decide] at d
  rw [show clean true = 5 by decide,show prev 5 = 4 by decide] at v
  rw [show clean true = 5 by decide] at a b
  omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
