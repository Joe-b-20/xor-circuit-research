import EchoExtend
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

/-- The full view sees t. It must overlap a window of the outside
block that misses t, since the projected shared value is nonzero. -/
def possible (r t j : Nat) : Bool :=
  (Lens.window j).getLsbD t && positions.any (fun i =>
    block i == r && !(Lens.window i).getLsbD t && (Lens.window i &&& Lens.window j) != 0)

def rootsAt (r t : Nat) :=
  positions.filter fun j => possible r t j && !(dropHigh j && possible r t (j-1))

def capacityAt (r t : Nat) := ((rootsAt r t).map (fun j => (goals j).length)).sum

def exception (r t : Nat) := (r = 0 ∧ t%8 = 2) ∨ (r = 2 ∧ t%8 = 7)
instance (r t : Nat) : Decidable (exception r t) := by unfold exception;infer_instance

theorem geometry (b : r ∈ blocks) (n : t < 32) :
    capacityAt r t = 0 ∨ capacityAt r t = 4 ∨ capacityAt r t = 8 ∨
      (capacityAt r t = 12 ∧ exception r t) := by
  have table : blocks.all (fun r => (List.range 32).all (fun t =>
    decide (capacityAt r t = 0 ∨ capacityAt r t = 4 ∨ capacityAt r t = 8 ∨
      (capacityAt r t = 12 ∧ exception r t)))) := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table r b)
    t (List.mem_range.mpr n))

theorem validRoot (q : Exact F T r) (z : T.getLsbD t) (y : j ∈ rootsAt r t) :
    j ∈ positions ∧ seeAt j T = T := by
  obtain ⟨s,l⟩ := List.mem_filter.mp y
  have u := (Bool.and_eq_true_iff.mp (show possible r t j from (Bool.and_eq_true_iff.mp l).1)).1
  refine ⟨s,Lens.intact s ((stageInfo q.valid.fr).2.2.1 _ q.base) ?_⟩
  intro n
  have := congrArg (fun v : Mask => v.getLsbD t) n
  simp [seeAt,z,u] at this

theorem pickRoot (s : j ∈ positions) (k : possible r t j) :
    ∃ l ∈ rootsAt r t, region l j := by
  by_cases y : dropHigh j && possible r t (j-1)
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp y
    obtain ⟨n,v⟩ := prevPlain a
    exact ⟨j-1,List.mem_filter.mpr ⟨v,by simp [b,n]⟩,.inr ⟨a,rfl⟩⟩
  exact ⟨j,List.mem_filter.mpr ⟨s,by simp [k,y]⟩,.inl rfl⟩

theorem reachable (q : Exact F T r) (z : T.getLsbD t) (v : Oriented F T g i j) :
    possible r t j := by
  have m := v.outside z
  have y : block i = r := regionMark q m
  have u := Trail.visible (seesKey q v) z
  have w := m.2.2.1
  have c : Lens.window i &&& Lens.window j ≠ 0 := by
    intro h
    have n := v.2.2.2.2.2.2
    apply projNZ q v
    unfold seeAt at n ⊢;bv_decide
  change awayAt i t at w
  unfold awayAt at u w
  exact Bool.and_eq_true_iff.mpr ⟨by simpa using u,List.any_eq_true.mpr
    ⟨i,(List.mem_filter.mp v.2.2.1).1,by simp [y,w];exact c⟩⟩

end
end MC.Cut.Strip.Echo
