import EvenTwo
import LeftUnder
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
theorem leftPairs (p : Valid F) (b : (F.filter (fun g => feed g || stray g)).length ≤ 11)
    (c : Clean F [5,6,7]) (e : spareCount F [5,6,7] 2 = 0)
    (m : x ∈ primary (col 2)) : x &&& stripe 1 ∈ stage F := by
  have tab : (primary (col 2)).all fun w => decide
      (tau w ≠ 0 ∧ w &&& stripe 1 ≠ 0 ∧ Triple.quiet w ∧ w ∉ inputs) := by native_decide
  obtain ⟨a,d,q,t⟩ := of_decide_eq_true (List.all_eq_true.mp tab x m)
  have z := p.ok.2 _ (RankEdit.over 2 (by decide) m)
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp ((List.mem_append.mp z).resolve_right t)
  obtain ⟨l,r⟩ := Flow.parents p h
  obtain ⟨n,j⟩ := Core.inputsNonzero p.ok.1 p.fr h
  have k : Triple.quiet g.1 = Triple.quiet g.2 := by
    apply Bool.eq_iff_iff.mpr
    simp only [Triple.quiet,act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q ⊢
    unfold val at q;bv_decide
  have u : Triple.quiet g.1 := by
    apply Classical.byContradiction;intro w
    have y := evenTwo p b l w
    have v := evenTwo p b r (fun o => w (k.trans o))
    apply a;rw [val,tauXor,y,v];rfl
  have v := k.symm.trans u
  by_cases i : g.1 &&& stripe 1 = 0
  · rw [val,BitVec.xor_comm]
    exact leftSplit p r l j n v u c e (by rw [BitVec.xor_comm];exact m) (by unfold val at d;bv_decide)
  exact leftSplit p l r n j u v c e m i

theorem paidFour (p : Valid F) (b : (F.filter (fun g => feed g || stray g)).length ≤ 11)
    (c : Clean F [5,6,7]) (e : spareCount F [5,6,7] 2 = 0) : 4 ≤ Joint.paid F 1 := by
  let W := (primary (col 2)).map (fun x => x &&& stripe 1)
  have tab : W.Nodup ∧ W.length = 4 ∧ W.all (fun x => x != 0 && !inputs.contains x) := by
    unfold W;native_decide
  have inc : W ⊆ (F.filter (Joint.used (stage F) 1)).map val := by
    intro x m
    have h := List.all_eq_true.mp tab.2.2 _ m
    have n : x ≠ 0 ∧ x ∉ inputs := by simpa using h
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have l := leftPairs p b c e my
    have u := (stageInfo p.fr).2.1 l
    obtain ⟨g,w,i⟩ := List.mem_map.mp ((List.mem_append.mp u).resolve_right n.2)
    refine List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨w,?_⟩,i⟩
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (i.symm ▸ l),bne_iff_ne.mpr (by rw [i];have := n.1;bv_decide)⟩
  have count := subLen tab.1 inc
  rw [tab.2.1,List.length_map] at count
  exact count

theorem budget (p : Valid F) (l : F.length ≤ 76) (h : Saturated F)
    (s : affected F ⊆ [0,2,3]) :
    pressure F + spareCount F [5,6,7] 2 + Joint.paid F 1 + Joint.paid F 2 ≤ 39 := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have lo := (Bundle.Stage.floor036parts v (by omega)).2.1
  have x6 := (Bundle.Stage.shape88 v (by omega)).six_lo
  have x7 := (Bundle.Stage.shape88 v (by omega)).seven_lo
  have z := (Bundle.Stage.balanced v (by omega)).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide,a] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have u := e 5 (by decide)
  have w := e 6 (by decide)
  have y := e 7 (by decide)
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have q := LastPressure.limit p (by decide) (by decide) c 2 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u w y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at lo x6 x7
  omega

theorem nine (p : Valid F) (l : F.length ≤ 76) (h : Saturated F)
    (s : affected F ⊆ [0,2,3]) : (F.filter Triple.helper).length ≤ 9 := by
  have j := budget p l h s
  obtain ⟨P,a,v,t,e⟩ := h.1
  obtain ⟨lo,hi,_⟩ := Bundle.Stage.paidFacts v (by omega)
  rw [a] at lo hi
  unfold LastPressure.pressure at j
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := Triple.eleven p
  apply Nat.le_of_not_gt;intro no
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have := paidFour p (by omega) c (by omega)
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap
