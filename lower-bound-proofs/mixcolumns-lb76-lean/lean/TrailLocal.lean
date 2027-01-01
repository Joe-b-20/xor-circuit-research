import TrailLedger
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

def losses (F : List Gate) (c : Point) :=
  (slots F).filter fun a => !(onBlock (block c.i) (dueHere F c) a.1 a.2)
def suffixLoss (F : List Gate) (c : Point) :=
  (laterLoss F c).filter fun b => block b.1 == block c.i

theorem Good.region (q : Good F c) :
    amountIn (block c.i) (Bundle.size (build F c)) =
    amountIn (block c.i) (rates F (dueHere F c)) + (bridgeSet F c).length := by
  have z : (fun j => if block j = block c.i then Bundle.size (build F c) j else 0) =
      fun j => (if block j = block c.i then rates F (dueHere F c) j else 0) +
        (if j = c.i then (bridgeSet F c).length else 0) := by
    funext j
    by_cases e : block j = block c.i
    · rw [if_pos e,if_pos e,q.size];rfl
    have n : j ≠ c.i := by intro u;subst j;contradiction
    simp [e,n]
  rw [amountIn,z,plusOne _ positions List.nodup_range,if_pos q.pos];rfl

theorem Good.regionalLoss (q : Good F c) :
    (earlyLost F c).length + (suffixLoss F c).length ≤ (losses F c).length := by
  unfold suffixLoss laterLoss
  rw [List.filter_filter]
  apply MC.Cut.disjoint
  · intro a m
    obtain ⟨⟨v,e,_⟩,l⟩ := of_decide_eq_true m
    simp [onBlock,e,dueHere,v,l]
  · intro a m
    obtain ⟨e,y⟩ := Bool.and_eq_true_iff.mp m
    obtain ⟨v,l⟩ := of_decide_eq_true y
    simp [onBlock,beq_iff_eq.mp e,dueHere,(q.dom _).2.2 _ v,l]
  intro a m v
  exact (q.dom _).2.2 _ (of_decide_eq_true (Bool.and_eq_true_iff.mp v).2).1
    (of_decide_eq_true m).1.1

theorem Good.localBound (q : Good F c) :
    CanSave F (block c.i) (1 + (suffixLoss F c).length) := by
  refine ⟨_,rfl,q.planOK,?_⟩
  rw [q.region]
  have z := regionBill F (block c.i) (dueHere F c)
  change (losses F c).length + _ = _ at z
  have := q.regionalLoss
  have := q.bridgesBound
  have := q.cover
  omega

theorem Good.localSkip (q : Good F c) (u : Sends F c.t (tip c) b) :
    b ∈ suffixLoss F c := by
  refine List.mem_filter.mpr ⟨q.skipped u,beq_iff_eq.mpr ?_⟩
  have w := blockPlace F (val (tip c).2) b.1
  rw [u.2.2.2.2] at w;exact w.symm

def Forked (F : List Gate) (r : Nat) := ∃ t a, block a.1 = r ∧ ForkAt F t a

theorem shrink {n m : Nat} (v : CanSave F r n) (u : m ≤ n) : CanSave F r m := by
  obtain ⟨P,w,p,d⟩ := v
  exact ⟨P,w,p,by omega⟩

theorem localFork (p : Valid F) (v : Forked F r) : CanSave F r 3 := by
  obtain ⟨t,⟨i,g⟩,rfl,f⟩ := v
  obtain ⟨c,q,⟨_,b,d,s,u,n⟩,_,eq⟩ := firstFork p f
  change CanSave F (block i) 3
  rw [←eq]
  have l := subLen (xs:=[b,d]) (ys:=suffixLoss F c) (by simp [n]) (by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact q.localSkip s
    rcases List.mem_singleton.mp m with rfl
    exact q.localSkip u)
  exact shrink q.localBound (by simp only [List.length_cons,List.length_nil] at l;omega)

end
end MC.Cut.Strip.Trail
