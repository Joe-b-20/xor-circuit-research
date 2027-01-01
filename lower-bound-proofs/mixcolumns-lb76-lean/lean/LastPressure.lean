import ThreeAt95
import SpecialRank
import SideDef
import StageIntervals
import PhysicalFamily
import IslandCharge
namespace MC.Cut.Strip.Fold.Triad.LastPressure
open Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Joint Routes Lens Flow Trail Portals Harbor Physical
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
variable {F : List Gate} {x : Mask} {g : Gate} {i : Nat}

private def claim (F : List Gate) (g : Gate) : Bool :=
  (act (val g) || stray g) && !(stage F).contains (val g)

private theorem windows : ∀ i ∈ [2,5,6,7],
    Lens.window i &&& (stripe 0 ||| stripe 3) = 0 ∧
      (Lens.window i &&& stripe 7 = 0 ∨
       Lens.window i &&& (stripe 1 ||| stripe 2 ||| stripe 4) = 0) := by native_decide

private theorem exclude (p : Valid F) {C : List Nat} (sC : C ⊆ [2,5,6,7]) (c : Clean F C)
    (m : g ∈ F) (q : claim F g) : ¬Taken F C g := by
  obtain ⟨a,z⟩ := Bool.and_eq_true_iff.mp q
  have nz : val g ∉ stage F := by simpa using z
  rintro (s | ⟨i,hi,h⟩)
  · exact nz s
  have w := Physical.inside p (sC.trans (by decide : [2,5,6,7] ⊆ positions)) c m hi h
  obtain ⟨u,v⟩ := windows i (sC hi)
  unfold seeAt at w
  unfold stray act Triple.high ext at a
  bv_decide

private theorem notStray (p : Valid F) (s : val g ∈ stage F) : stray g ≠ true := by
  intro q
  obtain ⟨k,w⟩ := Bool.and_eq_true_iff.mp q
  have n : nib 7 (val g) ≠ 0 := by
    intro e
    exact bne_iff_ne.mp w (by
      unfold Triple.high
      simpa using MC.Cut.extract 7 (by decide) (val g) 0 (e.trans (nib0 7).symm))
  have loc : val g &&& stripe 7 = val g := (stageInfo p.fr).2.2.1 _ s 7 (by decide) n
  have ne := bne_iff_ne.mp (Bool.and_eq_true_iff.mp k).2
  have off : stripe 7 &&& (stripe 1 ||| stripe 2 ||| stripe 4) = 0 := by decide
  unfold ext at ne
  bv_decide

private theorem pressureAccount (p : Valid F) (G : List Gate) :
    (G.filter Triple.live).length + (G.filter (fun g => feed g || stray g)).length ≤
      (G.filter (claim F)).length + (G.filter (Joint.used (stage F) 0)).length +
      (G.filter (Joint.used (stage F) 3)).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have disj : Triple.live g → (feed g || stray g) ≠ true := by
      intro l q
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp l
      rcases Bool.or_eq_true_iff.mp q with u | u
      · simp [u] at b
      simp [stray,a] at u
    have inc : Triple.live g ∨ (feed g || stray g) →
        claim F g ∨ Joint.used (stage F) 0 g ∨ Joint.used (stage F) 3 g := by
      intro u
      have h : act (val g) ∨ stray g := by
        rcases u with l | q
        · exact .inl (Bool.and_eq_true_iff.mp l).1
        exact (Bool.or_eq_true_iff.mp q).imp_left (fun f => (Bool.and_eq_true_iff.mp f).1)
      by_cases t : val g ∈ stage F
      · have a := h.resolve_right (notStray p t)
        have e : val g &&& stripe 0 ≠ 0 ∨ val g &&& stripe 3 ≠ 0 := by
          unfold act at a
          bv_decide
        right
        exact e.imp
          (fun k => Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr t,bne_iff_ne.mpr k⟩)
          (fun k => Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr t,bne_iff_ne.mpr k⟩)
      exact .inl (Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr h,by simpa using t⟩)
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

private theorem separateAll (p : Valid F) {C : List Nat} (sC : C ⊆ [2,5,6,7]) (n : C.Nodup) (c : Clean F C) (K : Gate → Bool)
    (outside : ∀ g ∈ F, K g → ¬Taken F C g ∧ ¬claim F g) :
    kept F + (C.map (Routes.size F)).sum +
      (F.filter (claim F)).length + (F.filter K).length ≤ F.length := by
  have h := Physical.separate p (sC.trans (by decide : [2,5,6,7] ⊆ positions)) n c
    (fun g => claim F g || K g) (fun g m t =>
      (Bool.or_eq_true_iff.mp t).elim (exclude p sC c m) (fun b => (outside _ m b).1))
  have eq : ∀ G : List Gate, G ⊆ F → (G.filter (claim F)).length + (G.filter K).length ≤
      (G.filter (fun g => claim F g || K g)).length := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      intro s
      obtain ⟨a,t⟩ := List.cons_subset.mp s
      have j := ih t
      have y : K g → claim F g → False := fun v => (outside g a v).2
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      cases w : K g <;> cases u : claim F g <;> simp [w,u] at y ⊢ <;> omega
  have := eq F (List.Subset.refl _)
  omega

def pressure (F : List Gate) :=
  (F.filter Triple.live).length + (F.filter (fun g => feed g || stray g)).length

theorem pressureMin (p : Valid F) : 34 ≤ pressure F := by
  have := Triple.sevenHelpers p
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := Triple.eleven p
  unfold pressure;omega


open Classical
noncomputable def spareGate (F : List Gate) (C : List Nat) (r : Nat) (g : Gate) : Bool :=
  decide (¬Taken F C g ∧ ¬act (val g) ∧ ¬stray g ∧ val g ∉ primary (col r))

noncomputable def spareCount (F : List Gate) (C : List Nat) (r : Nat) :=
  (F.filter (spareGate F C r)).length

theorem limit (p : Valid F) {C : List Nat} (hC : C ⊆ [2,5,6,7]) (n : C.Nodup)
    (c : Clean F C) (r : Nat) (s : r ∈ [2,5,6,7]) (e : ∀ i ∈ C, block r ≠ block i) :
    kept F + (C.map (Routes.size F)).sum + pressure F + 4 + spareCount F C r ≤
      F.length + Joint.paid F 0 + Joint.paid F 3 := by
  have sub : [2,5,6,7] ⊆ positions := by decide
  let K := fun g => (primary (col r)).contains (val g)
  have nd := (show ∀ j ∈ [2,5,6,7], (primary (col j)).Nodup by native_decide) _ s
  have cn := (show ∀ j ∈ [2,5,6,7], (primary (col j)).length = 4 by native_decide) _ s
  have inc : primary (col r) ⊆ (F.filter K).map val := by
    intro x m
    have a := p.ok.2 x (RankEdit.over r (sub s) m)
    have z : x ∉ inputs := by
      have b := (show ∀ j ∈ [2,5,6,7], (primary (col j)).all (fun x => !inputs.contains x) by native_decide) _ s
      simpa using List.all_eq_true.mp b _ m
    obtain ⟨g,u,rfl⟩ := List.mem_map.mp ((List.mem_append.mp a).resolve_right z)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨u,List.contains_iff_mem.mpr m⟩)
  have cnt := subLen nd inc
  rw [List.length_map,cn] at cnt
  have out : ∀ g ∈ F, K g → ¬Taken F C g ∧ ¬claim F g := by
    intro g m q
    have z := List.contains_iff_mem.mp (show (primary (col r)).contains (val g) from q)
    refine ⟨noOther p (hC.trans sub) c m (sub s) e z,?_⟩
    have b := (show ∀ j ∈ [2,5,6,7], (primary (col j)).all
      (fun x => !(act x || (!act x && ext x != 0 && Triple.high x != 0))) by native_decide) _ s
    have t : (act (val g) || stray g) = false := by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp b _ z
    simp [claim,t]
  let Q := spareGate F C r
  have hout : ∀ g ∈ F, (K g || Q g) → ¬Taken F C g ∧ ¬claim F g := by
    intro g m q
    rcases Bool.or_eq_true_iff.mp q with k|j
    · exact out g m k
    change spareGate F C r g = true at j
    unfold spareGate at j
    obtain ⟨t,a,b,_⟩ := of_decide_eq_true j
    exact ⟨t,by simp [claim,Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr b]⟩
  have part (G : List Gate) : (G.filter K).length + (G.filter Q).length =
      (G.filter (fun g => K g || Q g)).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      have d : Q g → ¬K g := by
        intro j k
        change spareGate F C r g = true at j
        unfold spareGate at j
        exact (of_decide_eq_true j).2.2.2 (List.contains_iff_mem.mp k)
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have sep := separateAll p hC n c (fun g => K g || Q g) hout
  rw [←part] at sep
  change _ + (F.filter Q).length ≤ _
  
  have := pressureAccount p F
  unfold pressure Joint.paid;omega
end MC.Cut.Strip.Fold.Triad.LastPressure
