import EchoCapacity
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def largeSide (r t j : Nat) :=
  (r = 0 ∧ t % 8 = 2 ∧ j = 2) ∨ (r = 2 ∧ t % 8 = 7 ∧ j = 1)

theorem largeWindows (b : r ∈ blocks) (n : t < 32) (v : 8 < capacityAt r t) :
    ∃ j, rootsAt r t = [j,3] ∧ largeSide r t j := by
  have table : blocks.all (fun r => (List.range 32).all (fun t =>
    decide (capacityAt r t ≤ 8 ∨
      (rootsAt r t = [2,3] ∧ r = 0 ∧ t % 8 = 2) ∨
      (rootsAt r t = [1,3] ∧ r = 2 ∧ t % 8 = 7)))) := by native_decide
  have a := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table r b)
    t (List.mem_range.mpr n))
  rcases a with h|⟨e,g,w⟩|⟨e,g,w⟩
  · omega
  · exact ⟨2,e,.inl ⟨g,w,rfl⟩⟩
  exact ⟨1,e,.inr ⟨g,w,rfl⟩⟩

def FullBand (F H : List Gate) (j : Nat) :=
  ∀ U f, Link F H j U silent f → wt (goals j) f = wt (band F j) U

def TwoRegions (F H : List Gate) (T : Mask) (r t j : Nat) :=
  largeSide r t j ∧ rootsAt r t = [j,3] ∧ System F H j T ∧ System F H 3 T ∧
    (band F j).length ≤ 4 ∧ (band F 3).length ≤ 8 ∧
    repeats F ≤ (band F j).length + (band F 3).length ∧
    (repeats F = 12 → (band F j).length = 4 ∧ (band F 3).length = 8 ∧
      FullBand F H j ∧ FullBand F H 3 ∧
      ∀ x k, Link F H j silent (unitAt x) k → wt (goals j) k ≤ 1)

theorem topCase (q : Exact F T r) (w : Prepared F T H) (z : T.getLsbD t) (v : 8 < repeats F) :
    ∃ j, TwoRegions F H T r t j := by
  have k : r ∈ affected F := by rw [q.focus];simp
  obtain ⟨j,m,l⟩ := largeWindows (List.mem_filter.mp k).1 (BitVec.lt_of_getLsbD z)
    (Nat.lt_of_lt_of_le v (repeatBound q z))
  obtain ⟨s,u⟩ := validRoot (j:=j) q z (by rw [m];simp)
  obtain ⟨s',u'⟩ := validRoot (j:=3) q z (by rw [m];simp)
  have a := system q w s u
  have b := system q w s' u'
  have y : Solo j := by unfold largeSide at l;unfold Solo;omega
  have y' : ¬Solo 3 := by simp [Solo]
  have e := ((sizeGoals s).resolve_right (fun p => p.1 y)).2
  have d := ((sizeGoals s').resolve_left (fun p => y' p.1)).2
  have n : ((Routes.shared F).map val).Nodup := injMapND ((gatesND q.valid.fr).filter _)
    (fun _ p _ k h => sameGate q.valid.fr (sharedMem.mp k).1 (sharedMem.mp p).1 h)
  have c := subLen n (fun _ m => coverAll q z m)
  rw [List.length_map,q.number,m,List.length_flatMap] at c
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at c
  have ap := a.capacity;have bp := b.capacity
  refine ⟨j,l,m,a,b,by omega,by omega,c,?_⟩
  intro h
  exact ⟨by omega,by omega,fun _ _ => a.isometry (by omega),fun _ _ => b.isometry (by omega),
    (soloMax q w s u y (by omega)).2⟩

end
end MC.Cut.Strip.Echo
