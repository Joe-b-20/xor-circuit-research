import MixBranch
import LowCert
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
variable {F G : List Gate} {g d : Gate} {x y z : Mask} {i : Nat}

namespace LowFacts

private theorem firstPaidSeven (p : Valid F) (hi : i ∈ positions) (paid : 1 ≤ Joint.paid F i) :
    ∃ g ∈ F, val g ∈ stage F ∧ val g &&& stripe i ≠ 0 ∧
      val g &&& stripe i = val g ∧ g.1 ∈ inputs ∧ g.2 ∈ inputs := by
  obtain ⟨g,mg⟩ := List.exists_mem_of_length_pos
    (show 0 < (F.filter (Joint.used (stage F) i)).length from paid)
  obtain ⟨k,t⟩ := List.mem_filter.mp mg
  obtain ⟨s,n⟩ := Bool.and_eq_true_iff.mp t
  let Q := ∃ g ∈ F, val g ∈ stage F ∧ val g &&& stripe i ≠ 0 ∧
      val g &&& stripe i = val g ∧ g.1 ∈ inputs ∧ g.2 ∈ inputs
  have pure (x : Mask) (m : x ∈ stage F) (a : x &&& stripe i ≠ 0) :
      x &&& stripe i = x := by
    have nz : nib i x ≠ 0 := fun d => a (by
      rw [extract _ hi x 0 (d.trans (nib0 _).symm)];simp)
    exact (stageInfo p.fr).2.2.1 x m i hi nz
  have w : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem k)
  suffices val g ∈ stage F → val g &&& stripe i ≠ 0 → val g ∉ inputs → Q from
    this (List.contains_iff_mem.mp s) (bne_iff_ne.mp n) (fresh_outside p.fr _ (List.mem_map_of_mem k))
  apply ancestors (P := fun x => x ∈ stage F → x &&& stripe i ≠ 0 → x ∉ inputs → Q) p.ok.1 _ _ w
  · intro x m _ _ _ o;exact (o m).elim
  intro a m left right st b out
  have e := pure _ st b
  obtain ⟨u,v⟩ := (stageInfo p.fr).2.2.2.1 _ m st
  have l : a.1 &&& stripe i ≠ 0 := by
    intro zero
    have d : a.2 &&& stripe i ≠ 0 := by unfold val at b;bv_decide
    have q := pure _ v d
    have eq : val a = a.2 := by unfold val at e ⊢;bv_decide
    exact (Nat.lt_irrefl _ (eq ▸ (Core.Trim.stampEarly p.ok.1 p.fr m).2))
  have r : a.2 &&& stripe i ≠ 0 := by
    intro zero
    have q := pure _ u l
    have eq : val a = a.1 := by unfold val at e ⊢;bv_decide
    exact (Nat.lt_irrefl _ (eq ▸ (Core.Trim.stampEarly p.ok.1 p.fr m).1))
  by_cases x : a.1 ∈ inputs
  · by_cases y : a.2 ∈ inputs
    · exact ⟨a,m,st,b,e,x,y⟩
    exact right v r y
  exact left u l x


theorem mixedWire (p : Valid F) (w : x ∈ wires F) (q : Triple.quiet x)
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

theorem oneGate (L : List Gate) (h : L.length < 2) : ∃ d : Gate, ∀ g ∈ L, g = d := by
  match L with
  | [] => exact ⟨(0,0),by simp⟩
  | [d] => exact ⟨d,by simp⟩
  | _::_::_ => simp at h;omega

open MC.MixedCheck
def code2 (x : Mask) : V := nib 2 x ++ nib 1 x
def spill2 (g : Gate) := pure2 g && !MC.MixedCheck.seeds.contains (code2 (val g))
def initial2 (g : Gate) := pure2 g && MC.MixedCheck.seeds.contains (code2 (val g))
theorem earlyTwo (p : Valid F) (s : Plan88 F) :
    2 ≤ (F.filter initial2).length := by
  obtain ⟨P,rfl,v,e⟩ := s
  obtain ⟨a,b,_⟩ := Bundle.Stage.paidFacts v (Nat.le_of_eq e)
  obtain ⟨g,m,_,n,r,h,j⟩ := firstPaidSeven p (i:=1) (by decide) a
  obtain ⟨t,k,_,o,q,u,w⟩ := firstPaidSeven p (i:=2) (by decide) b
  have checks : [1,2].all fun i => inputs.all fun x => inputs.all fun y =>
      decide (val (x,y) &&& stripe i ≠ 0 → val (x,y) &&& stripe i = val (x,y) → initial2 (x,y)) :=
    by native_decide
  have tab : ∀ i ∈ [1,2], ∀ x ∈ inputs, ∀ y ∈ inputs,
      val (x,y) &&& stripe i ≠ 0 → val (x,y) &&& stripe i = val (x,y) → initial2 (x,y) := by
    intro i a x c y d
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp checks _ a) _ c) _ d)
  have l : g ∈ P.root.filter initial2 := List.mem_filter.mpr ⟨m,tab 1 (by decide) _ h _ j n r⟩
  have g' : t ∈ P.root.filter initial2 := List.mem_filter.mpr ⟨k,tab 2 (by decide) _ u _ w o q⟩
  have neq : g ≠ t := by
    intro eq
    subst t
    unfold stripe at o r
    bv_decide
  have sub : [g,t] ⊆ P.root.filter initial2 := List.cons_subset.mpr ⟨l,List.cons_subset.mpr ⟨g',List.nil_subset _⟩⟩
  exact subLen (by simp [neq]) sub

theorem split2 (F : List Gate) :
    (F.filter initial2).length + (F.filter spill2).length = (F.filter pure2).length := by
  induction F with
  | nil => rfl
  | cons g G ih =>
    have a : initial2 g = (pure2 g && MC.MixedCheck.seeds.contains (code2 (val g))) := rfl
    have b : spill2 g = (pure2 g && !MC.MixedCheck.seeds.contains (code2 (val g))) := rfl
    simp only [List.filter_cons]
    grind only [List.length_cons]

theorem pad (L : List V) (h : L.length ≤ 2) : ∃ a b : V, ∀ t ∈ L, t = a ∨ t = b := by
  match L with
  | [] => exact ⟨0,0,by simp⟩
  | [x] => exact ⟨x,0,by simp⟩
  | [x,y] => exact ⟨x,y,by simp⟩
  | _::_::_::_ => simp at h

theorem localPool (p : Valid F) (s : Plan88 F) (n : (F.filter pure2).length ≤ 4) :
    ∃ a b : V, ∀ x ∈ wires F, seeAt 2 x = x → code2 x ∈ MC.MixedCheck.seeds ++ (a :: b :: MC.MixedCheck.goals) := by
  have := earlyTwo p s
  have := split2 F
  obtain ⟨a,b,h⟩ := pad ((F.filter spill2).map (fun g => code2 (val g))) (by rw [List.length_map];omega)
  refine ⟨a,b,?_⟩
  intro x m eq
  by_cases i : code2 x ∈ MC.MixedCheck.seeds
  · exact List.mem_append_left _ i
  apply List.mem_append_right
  by_cases o : x ∈ primary (col 2)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.contains_iff_mem.mp
      (List.all_eq_true.mp (show (primary (col 2)).all (fun x => MC.MixedCheck.goals.contains (code2 x))
        by native_decide) _ o)))
  have out : x ∉ inputs := fun t => i (List.contains_iff_mem.mp (List.all_eq_true.mp
    (show inputs.all (fun x => MC.MixedCheck.seeds.contains (code2 x)) by native_decide) _ t))
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right out)
  have ne : val g ≠ 0 := fun v => i (by rw [v];decide)
  have b1 : spill2 g := by
    simp [spill2,i,pure2,TwoHoles.aux2,eq,o,Triple.quiet,Triple.act,Triple.high,TwoHoles.in12]
    rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at eq
    unfold stripe at eq ⊢
    bv_decide
  have := h _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨u,b1⟩))
  simp only [List.mem_cons]
  exact this.imp_right Or.inl

theorem outsider (p : Valid F) 
    (only : ∀ h ∈ F.filter (mixed F), h = d)
    (u : g ∈ F) (q : Triple.quiet g.1 ≠ true → False) (w2 : Triple.quiet g.2 ≠ true → False) (w : seeAt 2 (val g) = val g ∧ val g ≠ 0)
    (e : ¬(seeAt 2 g.1 = g.1 ∧ seeAt 2 g.2 = g.2)) :
    val g = seeAt 2 (val d) := by
  have aux (x : Mask) (a : x ∈ wires F) (c : Triple.quiet x) (ne : seeAt 2 x ≠ x) :
      seeAt 2 x = 0 ∨ x = val d := by
    by_cases z : seeAt 2 x = 0
    · exact .inl z
    obtain ⟨h,k,rfl⟩ := mixedWire p a c ne z
    exact .inr (congrArg val (only h k))
  obtain ⟨l,r⟩ := Flow.parents p u
  have left := aux g.1 l (Classical.byContradiction q) (by simp only [seeAt,val] at e w ⊢; bv_decide)
  have right := aux g.2 r (Classical.byContradiction w2) (by simp only [seeAt,val] at e w ⊢; bv_decide)
  unfold seeAt val at left right w ⊢
  bv_decide


end LowFacts
open LowFacts MC.MixedCheck

theorem mixedTwiceLow (p : Valid F) (s : Plan88 F) (b : 4 ∉ Exterior.boundary F)
    (n : (F.filter pure2).length ≤ 4) : 2 ≤ (F.filter (mixed F)).length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨d,h⟩ := oneGate _ small
  obtain ⟨a,c,P⟩ := localPool p s n
  obtain ⟨O,⟨t,m,k⟩,Q⟩ := cert a c (code2 (seeAt 2 (val d)))
  rw [←show (primary (col 2)).map code2 = MC.MixedCheck.goals by native_decide] at m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,v,rfl⟩ := TwoHoles.hasGate p u
  have L : seeAt 2 (val g) = val g := beq_iff_eq.mp (List.all_eq_true.mp
    (show (primary (col 2)).all (fun x => seeAt 2 x == x) by native_decide) _ u)
  suffices seeAt 2 (val g) = val g → code2 (val g) ∉ O from this L k
  apply ancestors (P:=fun y => seeAt 2 y = y → code2 y ∉ O) p.ok.1 _ _
    (List.mem_append_left _ (List.mem_map_of_mem v))
  · intro y i _ _ j
    exact (Q _ j).2.2.1 (List.contains_iff_mem.mp (List.all_eq_true.mp
      (show inputs.all (fun x => MC.MixedCheck.seeds.contains (code2 x)) by native_decide) _ i))
  intro f i l r E j
  obtain ⟨o,z,w,K⟩ := Q _ j
  have tag : Exterior.tag (val f) = 4 := by
    unfold MC.MixedCheck.odd code2 nib at o
    rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at E
    unfold Exterior.tag stripe
    unfold stripe at E
    simp only [Mask,MC.MixedCheck.V] at E o ⊢
    bv_decide
  have clear := not_or.mp (fun b' => b (tag ▸ Exterior.touch p.ok i b'))
  have nz : val f ≠ 0 := fun eq => w (by rw [eq];decide)
  by_cases eq : seeAt 2 f.1 = f.1 ∧ seeAt 2 f.2 = f.2
  · obtain ⟨x,y⟩ := Flow.parents p i
    exact K _ (P _ x eq.1) _ (P _ y eq.2) (l eq.1) (r eq.2) (by
      unfold code2 val nib
      bv_decide)
  exact z (congrArg code2 (outsider p h i clear.1 clear.2 ⟨E,nz⟩ eq))

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
