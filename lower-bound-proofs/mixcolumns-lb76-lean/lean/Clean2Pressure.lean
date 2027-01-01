import AllBill
import QuietMatch
import LeakArithmetic
import ThreeProfiles

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
open Innovations (sums)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x : Mask}

def Pay (F : List Gate) (k : Nat) : Prop :=
  ∃ g ∈ F, val g ∈ primary (col k) ∧ (Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true)

def Bad6 (F : List Gate) : Prop :=
  ∃ g ∈ F, ¬Light6 (val g) ∧ seeAt 6 (val g) = val g ∧
    (Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true)

namespace ShortPrice
private theorem adjoin {L : Word} (d : (Innovations.sums L).Nodup)
    (a : x ∉ Innovations.sums L) : (Innovations.sums (x::L)).Nodup := by
  simp only [Innovations.sums]
  apply List.nodup_append.mpr
  refine ⟨d, List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h ((BitVec.xor_right_inj x).mp e)) d),?_⟩
  intro u m v n e
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp n
  apply a
  rw [show x = u ^^^ b by bv_decide]
  exact Innovations.add m h

private def okayTags : Word := [0,4] ++ (primary (col 5)).map Exterior.tag ++
  (primary (col 5)).map (fun y => Exterior.tag y ^^^ 4)

private theorem okayLight (h : Exterior.tag x ∈ okayTags) : Light6 x := by
  rw [show okayTags = ([0,4,0x20202000,0x20200020,0x20002020,0x00202020,
    0x20202004,0x20200024,0x20002024,0x00202024] : Word) by native_decide] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Exterior.tag,stripe] at h
  have eq : image true x = nib 6 x ++ nib 5 x := rfl
  simp only [Light6,eq,nib]
  clear eq
  unfold Mask at *
  bv_decide

private theorem firstSpan (F : List Gate) :
    ∃ W : Word, W ⊆ boundary F ∧ (sums W).Nodup ∧
    W.length = (if (boundary F).contains 4 then 1 else 0) ∧ sums W ⊆ [0,4] := by
  split
  · rename_i a
    exact ⟨[4],List.cons_subset.mpr ⟨List.contains_iff.mp a,List.nil_subset _⟩,
      by decide,rfl,by decide⟩
  exact ⟨[],List.nil_subset _,by decide,rfl,by decide⟩

private theorem middleSpan (p : Valid F) :
    ∃ W : Word, W ⊆ boundary F ∧ (sums W).Nodup ∧
    W.length = (if (boundary F).contains 4 then 1 else 0) + (if Pay F 5 then 1 else 0) ∧
    sums W ⊆ okayTags := by
  obtain ⟨W,m,d,l,s⟩ := firstSpan F
  have inc : sums W ⊆ okayTags := List.Subset.trans s (by native_decide)
  by_cases q : Pay F 5
  · rw [if_pos q]
    obtain ⟨g,t,u,v⟩ := q
    have out : Exterior.tag (val g) ∉ sums W := by
      have table : (primary (col 5)).all (fun y => !([0,4] : Word).contains (Exterior.tag y)) := by
        native_decide
      intro a
      have z := List.all_eq_true.mp table _ u
      simp only [Bool.not_eq_true'] at z
      exact Bool.false_ne_true (z.symm.trans (List.contains_iff.mpr (s a)))
    refine ⟨Exterior.tag (val g)::W,List.cons_subset.mpr ⟨Exterior.touch p.ok t v,m⟩,
      adjoin d out,by rw [List.length_cons,l],?_⟩
    intro y r
    rcases List.mem_append.mp r with a|b
    · exact inc a
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp b
    rcases List.mem_cons.mp (s k) with rfl|j
    · rw [show Exterior.tag (val g) ^^^ 0 = Exterior.tag (val g) from BitVec.xor_zero]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem u))
    rw [List.mem_singleton.mp j]
    exact List.mem_append_right _ (List.mem_map_of_mem (f:=fun y => Exterior.tag y ^^^ 4) u)
  rw [if_neg q]
  exact ⟨W,m,d,l,inc⟩

/-- The boundary mask 4, a paid column-five target and a non-light
    column-six value contribute independent boundary directions. -/
theorem rankFee (p : Valid F) :
    14 + (F.filter Exterior.charged).length + (if (Exterior.boundary F).contains 4 then 1 else 0) +
      (if Pay F 5 then 1 else 0) + (if Bad6 F then 1 else 0) ≤ Exterior.visible F := by
  have part := Exterior.visiblePartition F
  obtain ⟨W,m,d,l,s⟩ := middleSpan p
  by_cases b : Bad6 F
  · rw [if_pos b]
    obtain ⟨g,t,u,_,v⟩ := b
    have nd := adjoin d (x:=Exterior.tag (val g)) (fun h => u (okayLight (s h)))
    have r := Exterior.rank p.ok (List.cons_subset.mpr ⟨Exterior.touch p.ok t v,m⟩) nd
    rw [List.length_cons] at r
    omega
  rw [if_neg b]
  have := Exterior.rank p.ok m d
  omega
/-- Any nonlocal quiet parent carrying stripe 6 either spends one gate
    outside the named sets or supplies a stage mask on stripe 4. -/
private theorem mixedParent (p : Valid F) (m : x ∈ wires F)
    (q : Triple.quiet x) (a : x &&& stripe 6 ≠ 0) (d : seeAt 6 x ≠ x)
    (st : x &&& ~~~(Lens.window 6) ∈ stage F) :
    Blend F true ∨ 1 ≤ (F.filter foreign6).length := by
  have nx : x ∉ inputs := by
    intro t
    have tab : inputs.all (fun v => (v &&& stripe 6 == 0) || seeAt 6 v == v) := by native_decide
    exact d (beq_iff_eq.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp tab _ t)).resolve_left
      (fun e => a (beq_iff_eq.mp e))))
  obtain ⟨h,mh,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right nx)
  have act : Physical.active 6 h := bne_iff_ne.mpr a
  by_cases b : Physical.active 4 h
  · have t : val h &&& stripe 4 ≠ 0 := bne_iff_ne.mp b
    have mask : Lens.window 6 &&& stripe 4 = 0 := by decide
    have off : Lens.window 6 &&& TwoHoles.in12 = 0 := by decide
    have disj : stripe 4 &&& TwoHoles.in12 = 0 := by decide
    have e : (val h &&& ~~~(Lens.window 6)) &&& stripe 4 = val h &&& stripe 4 := by bv_decide
    have n : nib 4 (val h &&& ~~~(Lens.window 6)) ≠ 0 := by
      have w := e.symm ▸ t
      unfold nib;unfold stripe at w;bv_decide
    have u : (val h &&& ~~~(Lens.window 6)) &&& stripe 4 = val h &&& ~~~(Lens.window 6) :=
      (stageInfo p.fr).2.2.1 _ st 4 (by decide) n
    rw [e] at u
    have s4 : val h &&& stripe 4 ∈ stage F := by rw [u];exact st
    have no : val h ∉ rows false := by
      intro v
      have row := List.all_eq_true.mp (show (rows false).all
        (fun x => x &&& stripe 6 == 0) by native_decide) _ v
      exact a (beq_iff_eq.mp row)
    have y : extra false h := Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨q,b⟩,by simpa using no⟩
    have z : val h &&& TwoHoles.in12 = 0 := by bv_decide
    exact .inl ⟨h,mh,y,a,z,s4⟩
  right
  have y : foreign6 h := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨q,act⟩,by simpa using b⟩,bne_iff_ne.mpr d⟩
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mh,y⟩)

theorem finalSix (p : Valid F) (u : 6 ∈ affected F) (z : 6 ∉ branchBlocks F) :
    5 ≤ (F.filter loc6).length + (if Bad6 F then 1 else 0) +
      (if Blend F true then 1 else 0) + (F.filter foreign6).length := by
  have low := weak6 p u z
  by_cases bad : Bad6 F
  · rw [if_pos bad];omega
  by_cases mix : Blend F true
  · rw [if_pos mix];omega
  by_cases more : 1 ≤ (F.filter foreign6).length
  · omega
  suffices 5 ≤ (F.filter loc6).length by omega
  apply strong6 p u z
  intro g m _ _ a local6 away st
  by_cases ext : Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true
  · exact Classical.byContradiction (fun k => bad ⟨g,m,k,local6,ext⟩)
  have reg : Triple.quiet g.1 ∧ Triple.quiet g.2 := by grind
  obtain ⟨x,y⟩ := Flow.parents p m
  have t : g.2 &&& ~~~(Lens.window 6) = g.1 &&& ~~~(Lens.window 6) := by
    unfold seeAt val at local6;bv_decide
  have both : seeAt 6 g.1 ≠ g.1 ∧ seeAt 6 g.2 ≠ g.2 := by
    unfold seeAt at away ⊢;bv_decide
  have nz : val g &&& stripe 6 ≠ 0 := bne_iff_ne.mp a
  exfalso
  by_cases r : g.1 &&& stripe 6 ≠ 0
  · exact (mixedParent p x reg.1 r both.1 st).elim mix more
  have v : g.2 &&& stripe 6 ≠ 0 := by unfold val at nz;bv_decide
  exact (mixedParent p y reg.2 v both.2 (by rw [t];exact st)).elim mix more

theorem noPay (n : ¬Pay F 5) (g : Gate) (t : g ∈ F) (h : val g ∈ rows false) :
    Triple.quiet g.1 ∧ Triple.quiet g.2 :=
  ⟨Classical.byContradiction fun a => n ⟨g,t,h,.inl a⟩,
    Classical.byContradiction fun a => n ⟨g,t,h,.inr a⟩⟩

/-- The part of the physical bill from a clean second route. Neither
    the routed cost nor the state of the seventh route is prescribed. -/
theorem cleanBill (p : Valid F) (c : Clean F [2]) (m : 6 ∈ affected F)
    (z : 6 ∉ branchBlocks F) :
    40 + (F.filter Exterior.charged).length + Joint.paid F 5 + min (Joint.paid F 4) 3 +
      (if (Exterior.boundary F).contains 4 then 1 else 0) +
      (if Blend F false then 1 else 0) ≤ F.length := by
  have v := rankFee p
  have a := clean2BillCount p c
  have w := finalSix p m z
  have cert (k : Bool) : decide (Blend F k) → ∃ g, blended F k g := of_decide_eq_true
  have u := Nat.min_le_left (Joint.paid F 4) 3
  have k := Nat.min_le_right (Joint.paid F 4) 3
  by_cases q : Pay F 5
  · have d := stageMix p u k _ _ (cert false) (cert true)
    simp only [decide_eq_true_eq] at d
    rw [if_pos q] at v;omega
  have d := mixBound p u k (noPay q) _ _ (cert false) (cert true)
  simp only [decide_eq_true_eq] at d
  rw [if_neg q] at v;omega

theorem cleanPlanBill (p : Valid F) (s : Plan88 F) (c : Clean F [2])
    (m : 6 ∈ affected F) (z : 6 ∉ branchBlocks F) :
    77 + Exterior.over F ≤ F.length := by
  have v := rankFee p
  have a := clean2BillCount p c
  have w := finalSix p m z
  have x := mixPrice p s (Pay F 5) noPay
  have := Exterior.overCost32 p.ok
  omega

end ShortPrice

/-- One unbranched affected route suffices, even if route 5 branches. -/
theorem price2 (p : Valid F) (c : Clean F [2]) (m : 6 ∈ affected F)
    (z : 6 ∉ branchBlocks F) {C : Nat}
    (fee : C + Exterior.over F ≤ (F.filter Exterior.charged).length) :
    40 + C + Exterior.over F + Joint.paid F 5 + min (Joint.paid F 4) 3 +
      (if (Exterior.boundary F).contains 4 then 1 else 0) +
      (if Blend F false then 1 else 0) ≤ F.length := by
  have := ShortPrice.cleanBill p c m z
  omega

theorem twoAny (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (z6 : 6 ∉ branchBlocks F) : 2 ∈ affected F := by
  apply Classical.byContradiction;intro n
  have c : Clean F [2] := cleanOf F (by decide) (List.Subset.refl _) (by simpa using n)
  have t := ((required p.ok l).resolve_left n).2
  have := ShortPrice.cleanPlanBill p s c t z6
  omega

/-- The analogous restriction at physical size 76 when the stronger
    visible charge is available. -/
theorem twoAt34 (p : Valid F) (l : F.length ≤ 76) (z : 6 ∉ branchBlocks F)
    (fee : 34 + Exterior.over F ≤ (F.filter Exterior.charged).length) :
    2 ∈ affected F ∨ (5 ∈ affected F ∧ 6 ∈ affected F ∧
      Exterior.over F + Joint.paid F 4 + Joint.paid F 5 +
        (if (Exterior.boundary F).contains 4 then 1 else 0) +
        (if Blend F false then 1 else 0) ≤ 2) := by
  by_cases n : 2 ∈ affected F
  · exact .inl n
  have c : Clean F [2] := cleanOf F (by decide) (List.Subset.refl _) (by simpa using n)
  obtain ⟨a,b⟩ := (required p.ok l).resolve_left n
  have := price2 p c b z fee
  exact .inr ⟨a,b,by omega⟩

#print axioms twoAny
#print axioms twoAt34
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
