import PortalsFault
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}

structure Profile (F : List Gate) (r s t : Nat) (D : Mask → Prop) : Prop where
  ok : Valid F
  focus : affected F = [r]
  fault : Fault F s t D
  imports : ∀ a ∈ arrivals F r, D (signal F a)

theorem firstArrival (p : Valid F) (z : affected F = [r]) :
    r ∈ blocks ∧ ∃ a, a ∈ arrivals F r := by
  have k : r ∈ affected F := by simp [z]
  obtain ⟨m,b⟩ := List.mem_filter.mp k
  obtain ⟨t,i,g,h,_,v⟩ := originIn p (of_decide_eq_true b)
  exact ⟨m,(i,g),(fromEntry p (a:=(i,g)) (t:=t) (entryMem.mpr ⟨v,h⟩)).1⟩

theorem classify (p : Valid F) (v : routedCost F ≤ 91) (z : affected F = [r]) :
    ∃ s t D, Profile F r s t D ∧ (s ≠ t → (arrivals F r).length = 1) := by
  obtain ⟨m,k,h⟩ := firstArrival p z
  obtain ⟨c,b⟩ := bounded p m v
  have simple (a : Spot) (ma : a ∈ arrivals F r) (st : signal F a ∈ stage F)
      (u : ∀ y ∈ arrivals F r, signal F y = signal F a) :
      ∃ s t D, Profile F r s t D ∧ (s ≠ t → (arrivals F r).length = 1) := by
    obtain ⟨s,l⟩ := oneStage p st (arrival.mp ma).2.2.2
    exact ⟨s,s,_,⟨p,z,l,fun y n => .inr (u y n)⟩,fun f => (f rfl).elim⟩
  match e : arrivals F r with
  | [] => rw [e] at h;contradiction
  | [a] =>
    have ma : a ∈ arrivals F r := by simp [e]
    by_cases st : signal F a ∈ stage F
    · simpa only [e] using simple a ma st (by simp [e])
    obtain ⟨u,l,b,_⟩ := importedValue p ma st
    obtain ⟨s,t,d⟩ := twoStage p (arrival.mp ma).1 (nonstage (arrival.mp ma).2.1) l b
    exact ⟨s,t,_,⟨p,z,d,by simp only [e,List.mem_singleton];rintro _ rfl;exact .inr u⟩,
      fun _ => rfl⟩
  | [a,d] =>
    have n : a ≠ d := by
      have nd : (arrivals F r).Nodup := (slotsDistinct p).filter _
      simpa [e] using nd
    have u := pairLaw p v e
    have ma : a ∈ arrivals F r := by simp [e]
    simpa only [e] using simple a ma (equalStage p ma (by simp [e]) n u) (by simp [e,u])
  | [a,j,d] =>
    have l : (arrivals F r).length = 3 := by simp [e]
    have st {a} (h : a ∈ arrivals F r) := tripleStage p m v l h
    have ma : a ∈ arrivals F r := by simp [e]
    have mj : j ∈ arrivals F r := by simp [e]
    have md : d ∈ arrivals F r := by simp [e]
    rcases tripleLaw p (b l) e with ⟨w,y⟩|y
    · simpa only [e] using simple a ma (st ma) (by simp [e,←w,←y])
    obtain ⟨i,w⟩ := planeFault p (st ma) (st mj) (st md) (arrival.mp ma).2.2.2
      (arrival.mp mj).2.2.2 (arrival.mp md).2.2.2 y
    refine ⟨i,i,_,⟨p,z,w,?_⟩,fun n => (n rfl).elim⟩
    simp [e,plane];bv_decide
  | _::_::_::_::_ =>
    rw [e] at c;simp at c

end
end MC.Cut.Strip.Portals
