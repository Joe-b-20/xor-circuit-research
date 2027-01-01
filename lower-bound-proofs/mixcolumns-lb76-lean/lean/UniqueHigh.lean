import NibHigh
import InjectKeys
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

/-- In the absence of pure helpers, each nonzero low label occurring on
    only one side fixes its high bits uniquely. -/
theorem pureHighUnique (p : Valid F) (s : Triple.Pair i j) (a : (P F i j).length = 0)
    (m : x ∈ wires F) (n : y ∈ wires F) (e : nib i x = nib i y)
    (u : nib i x ≠ 0) (v : nib j x = 0) (w : nib j y = 0) : nib 7 x = nib 7 y := by
  have known (z) (r : z ∈ wires F) (k : nib j z = 0) :
      face i z ∈ MC.Side.base ++ MC.Side.targets := by
    by_cases d : face i z ∈ MC.Side.base ++ MC.Side.targets
    · exact d
    rcases liveSource p s r with b | ⟨g,h,t,o,q⟩
    · exact List.mem_append.mpr (.inl b)
    have pg : pureHelper i j g := by
      unfold pureHelper aux
      rw [o,q,k,t]
      simp [d]
    have m' : face i (val g) ∈ P F i j :=
      List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨h,pg⟩,rfl⟩
    have := List.length_pos_of_mem m'
    omega
  let K := MC.Side.base ++ MC.Side.targets
  have tab : K.all (fun x => K.all (fun y => decide (x.extractLsb' 0 4 = y.extractLsb' 0 4 →
      x.extractLsb' 0 4 ≠ 0 → x = y))) := by native_decide
  have r := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab _
    (known x m v)) _ (known y n w))
  unfold face at r
  bv_decide

theorem injectMixed (p : Valid F) (a : (P F 0 3).length = 0) (b : (P F 3 0).length = 0)
    (m : g ∈ F) (q : inject7 g) :
    Triple.helper g ∧ nib 0 (val g) ≠ 0 ∧ nib 3 (val g) ≠ 0 := by
  obtain ⟨w,t⟩ := of_decide_eq_true q
  have mem : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have hi : nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 := nibXor _ _ _
  have zl : nib 0 (val g) = nib 0 g.1 ^^^ nib 0 g.2 := nibXor _ _ _
  have zr : nib 3 (val g) = nib 3 g.1 ^^^ nib 3 g.2 := nibXor _ _ _
  have par := Flow.parents p m
  have u : ∃ y ∈ wires F, lowKey (val g) = lowKey y ∧ nib 7 (val g) ≠ nib 7 y := by
    unfold lowKey at t ⊢
    simp only [Prod.mk.injEq] at t ⊢
    rcases t with t|t
    · exact ⟨g.2,par.2,by bv_decide⟩
    exact ⟨g.1,par.1,by bv_decide⟩
  obtain ⟨y,n,k,l⟩ := u
  obtain ⟨e,h⟩ := Prod.mk.inj k
  have uv : nib 0 (val g) ≠ 0 ∧ nib 3 (val g) ≠ 0 := by
    unfold lowKey at w
    constructor
    · intro z
      exact l (pureHighUnique p (.inr ⟨rfl,rfl⟩) b mem n h (fun d => w (Prod.ext z d)) z (e.symm.trans z))
    intro z
    exact l (pureHighUnique p (.inl ⟨rfl,rfl⟩) a mem n e (fun d => w (Prod.ext d z)) z (h.symm.trans z))
  have live_g : Triple.live g := by
    have act : Triple.act (val g) := by
      apply bne_iff_ne.mpr
      have := uv.1
      unfold nib at this
      unfold stripe
      bv_decide
    have v : ¬Triple.quiet g.1 ∧ ¬Triple.quiet g.2 := by
      have c (x : Mask) (h : Triple.quiet x) : nib 0 x = 0 ∧ nib 3 x = 0 ∧ nib 7 x = 0 := by
        obtain ⟨k,t⟩ := Prod.mk.inj ((quietView (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)).mp h)
        unfold face at k
        bv_decide
      unfold lowKey at t
      simp only [Prod.mk.injEq] at t
      constructor <;> intro r <;> have := c _ r <;> bv_decide
    simp [Triple.live,feed,act,v.1,v.2]
  have non : ¬Triple.terminal g := by
    intro o
    have tr := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp o).2
    exact tr.elim (fun r => uv.2 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp r).1))
      (fun r => uv.1 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp r).1))
  exact ⟨by simp [Triple.helper,live_g,non],uv⟩

end
end MC.Cut.Strip.Fold.Triad.TwoGap
