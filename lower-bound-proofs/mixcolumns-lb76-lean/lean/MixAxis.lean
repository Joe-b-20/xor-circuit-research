import PureRank
import LowNeeded
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

/-- A source enters the j-active computation from a parent with zero j
component. The other parent must carry j. -/
def parent0 (j : Nat) (g : Gate) := if nib j g.1 = 0 then g.1 else g.2
def sourceGates (F : List Gate) (j : Nat) := F.filter fun g =>
  decide (Triple.helper g ∧ nib j (val g) ≠ 0 ∧ nib j (parent0 j g) = 0)

theorem sourceClosure (p : Valid F) (s : Triple.Pair i j) {V : List Nib}
    (cover : (sourceGates F j).map (fun g => nib i (parent0 j g)) ⊆ nibSums V)
    (m : x ∈ wires F) (t : nib j x ≠ 0) : nib i x ∈ nibSums V := by
  revert t
  apply ancestors (P:=fun y => nib j y ≠ 0 → nib i y ∈ nibSums V) p.ok.1 _ _ m
  · intro y u _ t
    have tab : inputs.all (fun v => decide (nib i v = 0 ∨ nib j v = 0)) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    rw [(of_decide_eq_true (List.all_eq_true.mp tab y u)).resolve_right t]
    exact nibZero _
  intro g mg l r t
  by_cases u : nib i (val g) = 0
  · rw [u];exact nibZero _
  have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  have clean (y : Mask) (h : Triple.quiet y) : nib i y = 0 ∧ nib j y = 0 := by
    obtain ⟨k,t⟩ := Prod.mk.inj ((quietView s).mp h)
    exact ⟨by unfold face at k;bv_decide,t⟩
  by_cases a : Triple.quiet g.1
  · obtain ⟨x,y⟩ := clean _ a
    rw [show nib i (val g) = nib i g.2 by bv_decide];exact r (by bv_decide)
  by_cases b : Triple.quiet g.2
  · obtain ⟨x,y⟩ := clean _ b
    rw [show nib i (val g) = nib i g.1 by bv_decide];exact l (by bv_decide)
  have active : Triple.act (val g) := by
    apply bne_iff_ne.mpr
    have si : i = 0 ∨ i = 3 := s.imp And.left And.left
    rcases si with rfl|rfl <;> unfold nib at u <;> unfold stripe <;> bv_decide
  have non : ¬Triple.terminal g := by
    intro o
    have tr := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp o).2
    have z : nib 3 (val g) = 0 ∨ nib 0 (val g) = 0 :=
      tr.imp (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
        (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z.elim t u
    exact z.elim u t
  have help : Triple.helper g := by simp [Triple.helper,Triple.live,feed,active,a,b,non]
  have src (e : nib j (parent0 j g) = 0) : nib i (parent0 j g) ∈ nibSums V :=
    cover (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,decide_eq_true ⟨help,t,e⟩⟩,rfl⟩)
  rw [iv]
  by_cases c : nib j g.1 = 0
  · rw [show parent0 j g = g.1 by rw [parent0,if_pos c]] at src;exact nibAdd (src c) (r (by bv_decide))
  by_cases d : nib j g.2 = 0
  · rw [show parent0 j g = g.2 by rw [parent0,if_neg c]] at src;exact nibAdd (l c) (src d)
  exact nibAdd (l c) (r d)

theorem dimension (p : Valid F) (s : Triple.Pair i j) :
    ∃ V : List Nib, 5 + V.length + (P F i j).length ≤ (F.filter Triple.helper).length ∧
      (∀ x ∈ wires F, nib j x ≠ 0 → nib i x ∈ nibSums V) ∧
      (∀ v ∈ D F i j, v.extractLsb' 0 4 ∈ nibSums V) := by
  obtain ⟨L,sub,nd,cover⟩ := basisNib (sourceGates F j) (fun g => nib i (parent0 j g))
  let V := L.map (fun g => nib i (parent0 j g))
  have h : L ⊆ F := fun _ m => (List.mem_filter.mp (sub.subset m)).1
  have n : L.Nodup := ((gatesND p.fr).filter _).sublist sub
  have cost := pureRank p s L (parent0 j) h n (by
    intro g m
    obtain ⟨a,b,c⟩ := of_decide_eq_true (List.mem_filter.mp (sub.subset m)).2
    refine ⟨a,b,?_,c⟩;unfold parent0;split <;> simp) nd
  have view : ∀ x ∈ wires F, nib j x ≠ 0 → nib i x ∈ nibSums V :=
    fun _ m t => sourceClosure p s cover m t
  have mixed (a : Gate) (m : a ∈ M F i j) : nib i (val a) ∈ nibSums V := by
    obtain ⟨r,t⟩ := List.mem_filter.mp m
    exact view _ (tailVal (List.mem_map_of_mem r)) (bne_iff_ne.mp (Bool.and_eq_true_iff.mp t).2)
  refine ⟨V,by simpa [V] using cost,view,?_⟩
  intro v m
  rcases seedLow _ m with ⟨a,l,e⟩|⟨a,l,b,k,_,e⟩
  · rw [←e];exact mixed _ l
  rw [←e];exact nibAdd (mixed _ l) (mixed _ k)
end
end MC.Cut.Strip.Fold.Triad.TwoGap
