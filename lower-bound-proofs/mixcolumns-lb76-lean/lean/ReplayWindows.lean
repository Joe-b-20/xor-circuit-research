import ReplayJoint
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

/-- The only geometries allowing more than four repeats without
a common intersection stripe. The second coordinate is a stripe. -/
def splitWindows (r t : Nat) : Prop :=
  (r = 0 ∧ t%8 = 2) ∨ (r = 2 ∧ t%8 = 7) ∨ (r = 3 ∧ t%8 = 1)
instance (r t : Nat) : Decidable (splitWindows r t) := by unfold splitWindows;infer_instance

def allOverlap (r t l : Nat) :=
  positions.all fun i => positions.all fun j =>
    !(block i == r && !(Lens.window i).getLsbD t && (Lens.window j).getLsbD t) ||
    ((Lens.window i &&& Lens.window j) &&& stripe l) == (Lens.window i &&& Lens.window j)

theorem windowCheck (m : r ∈ blocks) (n : t < 32) (v : 4 < Echo.capacityAt r t)
    (d : ¬splitWindows r t) : ∃ l ∈ positions, l ≠ 1 ∧ l ≠ 4 ∧ allOverlap r t l := by
  have table : ∀ r ∈ blocks, ∀ t ∈ List.range 32,
      Echo.capacityAt r t ≤ 4 ∨ splitWindows r t ∨ positions.any (fun l => l != 1 && l != 4 && allOverlap r t l) := by
    native_decide
  obtain ⟨l,s,h⟩ := List.any_eq_true.mp (((table _ m _ (List.mem_range.mpr n)).resolve_left
    (Nat.not_le_of_lt v)).resolve_left d)
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨l,s,h.1.1,h.1.2,h.2⟩

theorem oneClearStripe (q : Exact F T r) (w : T.getLsbD t) (d : 4 < Echo.capacityAt r t)
    (a : ¬splitWindows r t) :
    ∃ i ∈ positions, i ≠ 1 ∧ i ≠ 4 ∧ ∀ x ∈ limits F T, x &&& stripe i = x := by
  have z : r ∈ affected F := by rw [q.focus];simp
  obtain ⟨l,s,n1,n4,c⟩ := windowCheck (List.mem_filter.mp z).1 (BitVec.lt_of_getLsbD w)
    d a
  refine ⟨l,s,n1,n4,?_⟩
  intro x m
  obtain ⟨g,v,rfl⟩ := List.mem_map.mp m
  obtain ⟨h,b⟩ := sharedMem.mp (List.mem_filter.mp v).1
  obtain ⟨i,j,o⟩ := orient q h b
  have e := o.outside w
  have y : block i = r := regionMark q e
  have off : (Lens.window i).getLsbD t = false := e.2.2.1
  have on : (Lens.window j).getLsbD t = true := by
    simpa [awayAt] using Trail.visible (Echo.seesKey q o) w
  have f := List.all_eq_true.mp (List.all_eq_true.mp c i (List.mem_filter.mp o.2.2.1).1)
    j (List.mem_filter.mp o.2.2.2.1).1
  simp only [y,on,off,beq_self_eq_true,Bool.not_false,Bool.and_true,
    Bool.not_true,Bool.false_or,beq_iff_eq] at f
  have l1 := o.2.2.2.2.2.1
  have l2 := o.2.2.2.2.2.2
  unfold Flow.rest seeAt at l1
  unfold seeAt at l2
  bv_decide

theorem onlyThree (q : Exact F T r) (l : TreeLaw F T h k) (w : T.getLsbD t)
    (a : ¬splitWindows r t) : 85 + Routes.absent F ≤ F.length := by
  by_cases d : 4 < repeats F
  · obtain ⟨i,s,_,_,m⟩ := oneClearStripe q w (Nat.lt_of_lt_of_le d (Echo.repeatBound q w)) a
    exact sameStripe85 q l ⟨i,s,m⟩
  have := Routes.balance F
  by_cases m : 0 < repeats F
  · have := Lens.ninety q.valid m;omega
  have := Routes.route88 q.valid
  omega

end
end MC.Cut.Strip.Replay
