import ShiftCertificate
import QuietGifts

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.QuietGifts (Val ready rankReady)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}

/-- The unpaid output column, the already clean column, and the stripe
    on which additional quiet work can be charged. -/
def target (h : Bool) : Nat := if h then 6 else 5
def clean (h : Bool) : Nat := if h then 5 else 6
def side (h : Bool) : Nat := if h then 6 else 4
def rows (h : Bool) := primary (col (target h))
def image (h : Bool) (x : Mask) := nib (target h) x ++ nib (target h - 1) x

private def recover (h : Bool) (t : Val) : Mask :=
  (if t = 227 then 0x04040602#32 else if t = 214 then 0x04060204#32 else
   if t = 188 then 0x06020404#32 else 0x02040406#32) <<< (target h - 2)

private def time (F : List Gate) (h : Bool) (t : Val) := stamp F (recover h t)

def relevant (h : Bool) (g : Gate) := Triple.quiet (val g) && active (side h) g
def extra (h : Bool) (g : Gate) := relevant h g && !(rows h).contains (val g)
def gifts (F : List Gate) (h : Bool) := ((F.filter (extra h)).map (fun g => image h (val g))) ++
  (Exterior.captured F shortRows).map (image h)

variable (h : Bool)

private theorem timeSame (F : List Gate) (m : x ∈ rows h) :
    time F h (image h x) = stamp F x := by
  have tab : (rows h).all (fun x => recover h (image h x) == x) := by cases h <;> native_decide
  rw [time,beq_iff_eq.mp (List.all_eq_true.mp tab x m)]

private theorem hasGate (p : Valid F) (m : x ∈ rows h) : ∃ g ∈ F, val g = x := by
  cases h
  · exact Fifth.hasGate p m
  exact Six.hasGate p m

private theorem parentReady (m : y ∈ rows h) (u : x ∈ wires F)
    (r : Triple.quiet x) (d : stamp F x < stamp F y) :
    rankReady h (time F h) (image h y) (image h x) ∨ image h x ∈ gifts F h := by
  by_cases z : x ∈ rows h
  · left;right
    refine ⟨?_,by rw [timeSame h F z,timeSame h F m];exact d⟩
    exact of_decide_eq_true (List.all_eq_true.mp (show (rows h).all (fun a =>
      decide (image h a = 227 ∨ image h a = 214 ∨ image h a = 188 ∨ image h a = 121))
      by cases h <;> native_decide) x z)
  by_cases e : x &&& stripe (side h) = 0
  · left;left
    cases h <;> unfold side at e <;> unfold MC.QuietGifts.ready image target nib <;> unfold stripe at e <;>
      simp only [Bool.false_eq_true,if_false,if_true] at * <;> bv_decide
  rcases List.mem_append.mp u with v|v
  · obtain ⟨g,k,rfl⟩ := List.mem_map.mp v
    have n : g ∈ F.filter (extra h) := List.mem_filter.mpr ⟨k,by
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨r,bne_iff_ne.mpr e⟩,by simpa using z⟩⟩
    exact .inr (List.mem_append.mpr (.inl (List.mem_map_of_mem n)))
  exact .inl (.inl (of_decide_eq_true (List.all_eq_true.mp (show inputs.all
    (fun a => decide (MC.QuietGifts.ready h (image h a))) by cases h <;> native_decide) _ v)))

private theorem pad (H : List Val) (l : H.length ≤ 2) : ∃ a b, ∀ x ∈ H, x = a ∨ x = b := by
  match H with
  | [] => exact ⟨0,0,by simp⟩
  | [a] => exact ⟨a,0,by simp⟩
  | [a,b] => exact ⟨a,b,by simp⟩
  | _::_::_::_ => simp at l

/-- Quiet nonoutputs touching the unshared stripe and captured target
    rows jointly pay for three extra values beyond the four output gates. -/
theorem three (p : Valid F) :
    3 ≤ (F.filter (extra h)).length + (Exterior.captured F shortRows).length := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨a,b,d⟩ := pad (gifts F h) (by simp only [gifts,List.length_append,List.length_map];omega)
  apply MC.QuietGifts.exclude h a b (time F h)
  intro t m
  rw [←show (rows h).map (image h) = MC.QuietGifts.targets by cases h <;> native_decide] at m
  obtain ⟨u,q,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,k,rfl⟩ := hasGate h p q
  by_cases y : Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true
  · have mem : val g ∈ Exterior.captured F shortRows :=
      List.mem_filter.mpr ⟨(show rows h ⊆ shortRows by cases h <;> native_decide) q,
        List.contains_iff_mem.mpr (Exterior.touch p.ok k y)⟩
    exact ⟨image h (val g),0,by simp,.inr (d _ (List.mem_append.mpr
      (.inr (List.mem_map_of_mem mem)))),.inl (.inl (by cases h <;> decide))⟩
  obtain ⟨l,r⟩ := Flow.parents p k
  obtain ⟨v,w⟩ := stampEarly p.ok.1 p.fr k
  refine ⟨image h g.1,image h g.2,?_,
    (parentReady h q l (by exact Classical.byContradiction (fun a => y (.inl a))) v).imp_right (d _),
    (parentReady h q r (by exact Classical.byContradiction (fun a => y (.inr a))) w).imp_right (d _)⟩
  unfold image val;rw [nibXor,nibXor,BitVec.xor_append]

theorem seven (p : Valid F) :
    7 ≤ (F.filter (relevant h)).length + shortCost (Exterior.captured F shortRows).length := by
  have out : rows h ⊆ ((F.filter (relevant h)).filter (fun g => (rows h).contains (val g))).map val := by
    intro x m
    obtain ⟨g,u,rfl⟩ := hasGate h p m
    have t := List.all_eq_true.mp (show (rows h).all
      (fun x => Triple.quiet x && x &&& stripe (side h) != 0) by cases h <;> native_decide) _ m
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨u,t⟩,List.contains_iff_mem.mpr m⟩)
  have a := subLen (show (rows h).Nodup by cases h <;> native_decide) out
  rw [List.length_map,show (rows h).length = 4 by cases h <;> decide] at a
  have b : (F.filter (extra h)).length +
      ((F.filter (relevant h)).filter (fun g => (rows h).contains (val g))).length ≤
      (F.filter (relevant h)).length := by
    clear a out p
    induction F with
    | nil => simp
    | cons g F ih =>
      rw [List.filter_cons,List.filter_cons]
      cases q : relevant h g <;> cases t : (rows h).contains (val g) <;>
        simp only [List.filter_cons,extra,q,t,Bool.not_true,Bool.not_false,Bool.and_false, Bool.and_true,Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega
  have c := three h p
  unfold shortCost;repeat' first | omega | split

private def claim (F : List Gate) (h : Bool) (g : Gate) :=
  Seventh.raw F g || (relevant h g && !(stage F).contains (val g))

private theorem dollars (F G : List Gate) :
    (G.filter (Seventh.raw F)).length + (G.filter (relevant h)).length ≤
      (G.filter (claim F h)).length + (G.filter (Joint.used (stage F) (side h))).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    simp only [List.filter_cons]
    have d : Seventh.raw F g → relevant h g → False := by
      simp [Seventh.raw,relevant];grind
    have k : Seventh.raw F g ∨ relevant h g → claim F h g ∨ Joint.used (stage F) (side h) g := by
      rintro (a|a)
      · exact .inl (Bool.or_eq_true_iff.mpr (.inl a))
      by_cases w : (stage F).contains (val g)
      · exact .inr (Bool.and_eq_true_iff.mpr ⟨w,(Bool.and_eq_true_iff.mp a).2⟩)
      exact .inl (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨a,by simpa using w⟩)))
    grind only [List.length_cons]

private theorem outside (p : Valid F) (c : Clean F [2,clean h]) (m : g ∈ F)
    (a : claim F h g) : ¬Taken F [2,clean h] g := by
  have n : val g ∉ stage F := by
    intro n
    simp [claim,Seventh.raw,n] at a
  rintro (v|⟨i,b,u⟩)
  · exact n v
  have e := Physical.inside p (by cases h <;> decide) c m b u
  have off : Lens.window i &&& (stripe 0 ||| stripe 3 ||| stripe 7 ||| stripe (side h)) = 0 := by
    cases h <;> simp [clean] at b <;> rcases b with rfl|rfl <;> decide
  unfold seeAt at e
  simp only [claim,Seventh.raw,relevant,Physical.active,Bool.or_eq_true,Bool.and_eq_true] at a
  have hit : Triple.quiet (val g) = false ∨ val g &&& stripe (side h) ≠ 0 :=
    a.elim (fun q => .inl (by simpa using q.1)) (fun q => .inr (bne_iff_ne.mp q.1.2))
  simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_false_iff,Bool.not_eq_false',bne_iff_ne,beq_eq_false_iff_ne] at hit
  bv_decide

private theorem link (p : Valid F) {i : Nat} (m : i ∈ [2,5,6,7]) :
    12 ≤ Bundle.size (plan F) i + Joint.paid F i + Joint.paid F (prev i) := by
  have v := validPlan p
  have b := (Bundle.Stage.linkCost v m).2.1
  have q : Bundle.Stage.gain (plan F) (prev i) ≤ Joint.paid F (prev i) :=
    (Bundle.Stage.charge v (i:=prev i) (by
      simp at m;rcases m with rfl|rfl|rfl|rfl <;> decide)).1
  have n : i ≠ 0 ∧ i ≠ 3 := by simp at m;omega
  rw [Bundle.Stage.blockCost,if_neg n.1,if_neg n.2] at b
  exact Nat.le_trans b (Nat.add_le_add_left q _)

theorem cost (p : Valid F) (c : Clean F [2,clean h]) :
    24 + Exterior.visible F + (F.filter (relevant h)).length ≤ F.length := by
  have s : [2,clean h] ⊆ positions := by cases h <;> decide
  have a := Physical.separate p s (by cases h <;> decide) c (claim F h)
    (fun _ m => outside h p c m)
  have b := planSize F [2,clean h]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at a b
  have t := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at t
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at t
  have d := dollars h F F
  have u := Seventh.price F F
  have v := link p (i:=2) (by decide)
  have w := link p (i:=clean h) (by cases h <;> decide)
  unfold Exterior.visible
  unfold Joint.paid at *
  cases h <;> simp only [clean,side,if_true,Bool.false_eq_true,if_false,
    show prev 2 = 1 by decide,show prev 5 = 4 by decide,show prev 6 = 5 by decide] at * <;> omega

theorem withOver (p : Valid F) (c : Clean F [2,clean h]) :
    77 + over F + (if (boundary F).contains 4 then 1 else 0) ≤ F.length := by
  have := cost h p c
  have := seven h p
  have := (overPrice46 p.ok).2
  omega

/-- Holds for the supplied implementation, without any routed cost bound. -/
theorem cleanPair77 (ok : Computes F) (c : Clean F [2,5] ∨ Clean F [2,6]) :
    77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans (by omega) (MC.unrestricted76 w)⟩
  rcases c with c|c
  · have := withOver true p c;omega
  have := withOver false p c;omega

theorem required (ok : Computes F) (l : F.length ≤ 76) :
    2 ∈ affected F ∨ (5 ∈ affected F ∧ 6 ∈ affected F) := by
  by_cases a : 2 ∈ affected F
  · exact .inl a
  right
  constructor
  · apply Classical.byContradiction;intro b
    have t : Clean F [2,5] := cleanOf F (by decide) (List.Subset.refl _) (by
      intro j m;simp at m;rcases m with rfl|rfl
      · exact a
      exact b)
    have := cleanPair77 ok (.inl t)
    omega
  apply Classical.byContradiction;intro b
  have t : Clean F [2,6] := cleanOf F (by decide) (List.Subset.refl _) (by
    intro j m;simp at m;rcases m with rfl|rfl
    · exact a
    exact b)
  have := cleanPair77 ok (.inr t)
  omega

/-- Both three-block branches of the routed-cost-96 classification are impossible. -/
theorem fourAt96 (ok : Computes F) (l : F.length ≤ 76) (r : routedCost F = 96) :
    (affected F).length = 4 ∧ (branchBlocks F).length = 0 ∧ Saturated F := by
  rcases Core.Three.split96 ok l r with ⟨_,a⟩|q
  · have t := required ok l
    rcases a with ⟨a,_⟩|⟨a,_⟩ <;> rw [a] at t <;> simp at t
  exact q

#print axioms fourAt96

#print axioms cleanPair77
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
