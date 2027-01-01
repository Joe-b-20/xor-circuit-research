import PromotedTail
namespace MC.Cut.Strip.Fold.Triad.Six
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Physical Classical
set_option maxHeartbeats 790000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y : Mask} {g : Gate} {i : Nat}

private theorem disjoint6 {v w : Mask} (h : v &&& w = v) (f : w &&& stripe 6 = 0) :
    v &&& stripe 6 = 0 := by bv_decide

private theorem pieceInfo : pieces.all (fun y => decide (y ∉ inputs ∧ y &&& stripe 6 ≠ 0 ∧
        act y = false ∧ high y = 0 ∧ y ∉ primary (col 6))) = true := by native_decide

private theorem pieceLevel (p : Valid F) (h : Tight F) (m : val g ∈ pieces) (t : g ∈ F) :
    Joint.used (stage F) 6 g ∨ privateAt F 7 g := by
    obtain ⟨_,nz,na,nh,nt⟩ := of_decide_eq_true (List.all_eq_true.mp pieceInfo _ m)
    have nc : ¬claim F g := by simp [claim,na,stray,nh]
    have nf : ¬finalSix g := by simpa [finalSix]
    rcases (h.full g t).resolve_right (fun a => a.elim nc nf) with a|⟨j,jn,v⟩
    · exact .inl (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr a,bne_iff_ne.mpr nz⟩)
    have y := Physical.inside p (by decide) h.clean t jn v
    have e : j = 7 := by
      apply Classical.byContradiction; intro a
      have f : Lens.window j &&& stripe 6 = 0 := by
        simp at jn;rcases jn with rfl|rfl|rfl <;> first | contradiction | decide
      unfold seeAt at y
      exact nz (disjoint6 y f)
    subst j
    exact .inr v

theorem billPieces (p : Valid F) (h : Tight F) :
    4 ≤ Joint.paid F 6 + (F.filter (fun g => privateAt F 7 g && pieces.contains (val g))).length := by
  let R := fun g => privateAt F 7 g && pieces.contains (val g)
  have sub : pieces ⊆ (F.filter (Joint.used (stage F) 6)).map val ++ (F.filter R).map val := by
    intro x m
    have ni := (of_decide_eq_true (List.all_eq_true.mp pieceInfo x m)).1
    obtain ⟨g,t,rfl⟩ := List.mem_map.mp ((List.mem_append.mp (allPieces p h m)).resolve_right ni)
    rcases pieceLevel p h m t with a|v
    · exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨t,a⟩)))
    exact List.mem_append.mpr (.inr (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨t,Bool.and_eq_true_iff.mpr ⟨v,List.contains_iff_mem.mpr m⟩⟩)))
  have := subLen (by native_decide : pieces.Nodup) sub
  rw [List.length_append,List.length_map,List.length_map] at this
  rw [show pieces.length = 4 by native_decide] at this
  exact this

theorem pricePieces (p : Valid F) (h : Tight F) :
    14 ≤ Routes.size F 7 + Joint.paid F 7 + Joint.paid F 6 := by
  have w : pieces.all (fun x => decide (singleLane x = true ∧ nib 7 x = 0)) = true := by native_decide
  have t := tenThin p (i:=7) (by decide) (by decide) pieces (fun x m => of_decide_eq_true (List.all_eq_true.mp w x m))
  have v := billPieces p h
  have eq : ∀ H : Word, ∀ G : List Gate, (G.filter (thinRoute F 7 H)).length +
      (G.filter (fun g => privateAt F 7 g && H.contains (val g))).length = (G.filter (privateAt F 7)).length := by
    intro H G
    induction G with
    | nil => simp
    | cons g G ih =>
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      cases w : privateAt F 7 g <;> by_cases b : val g ∈ H <;>
        simp [w,b,thinRoute] at ih ⊢ <;> omega
  have := eq pieces F
  unfold Routes.size
  omega
theorem lock77 (p : Valid F) (c : Clean F [2,5,7]) (l : F.length ≤ 77)
    (price : 36 + Joint.paid F 0 + Joint.paid F 3 ≤
      kept F + Routes.size F 2 + Routes.size F 5 + Routes.size F 7) : Tight F := by
  have a := account p F
  have v := TwoGap.joint26 p
  have j := eleven p
  change _ ≤ _ + Joint.paid F 0 + Joint.paid F 3 at a
  have b := finalCount p
  have d := separateSix p c finalSix (fun _ => finalOutside p c)
  refine ⟨c,?_,fun _ m q => avoidsFive p (by omega) m q,by omega⟩
  let K := fun g => decide (¬Taken F [2,5,7] g ∧ ¬claim F g)
  have e := separateSix p c K (fun _ _ w => of_decide_eq_true w)
  have z : F.filter finalSix = F.filter K := by

    have i : (F.filter finalSix).filter K = F.filter finalSix := by
      apply List.filter_eq_self.mpr
      intro g m
      obtain ⟨v,w⟩ := List.mem_filter.mp m
      exact decide_eq_true (finalOutside p c v w)
    have sl : (F.filter finalSix).Sublist (F.filter K) := by
      rw [←i];exact List.Sublist.filter _ List.filter_sublist
    have := sl.length_le
    exact sl.eq_of_length (by omega)
  intro g m
  apply Classical.byContradiction;intro no
  have v : g ∈ F.filter K := List.mem_filter.mpr ⟨m,
    decide_eq_true ⟨fun a => no (.inl a),fun b => no (.inr (.inl b))⟩⟩
  rw [←z] at v
  exact no (.inr (.inr (List.mem_filter.mp v).2))


theorem tail036 (p : Valid F) (c : Clean F [2,5,7]) : 78 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨d,P,_,e,v,_,_,w⟩ := regionMinimum p
  have a := Bundle.Stage.link12 v (i:=2) (j:=1) (by decide) (by decide) (by decide)
  have b := Bundle.Stage.link12 v (i:=5) (j:=4) (by decide) (by decide) (by decide)
  have g := Bundle.Stage.link12 v (i:=7) (j:=6) (by decide) (by decide) (by decide)
  have y := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y
  have x2 := w 2 (by decide)
  have x5 := w 5 (by decide)
  have x7 := w 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at x2 x5 x7
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at a b g
  have u := lock77 p c (by omega) (by omega)
  have k := pricePieces p u
  have q := LastPressure.limit p (by decide) (by decide) c 6 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  have := TwoGap.joint37 p
  omega

#print axioms tail036
end
end MC.Cut.Strip.Fold.Triad.Six
