import TrailFree
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask} {H : List Gate}

def Seen (F : List Gate) (T : Mask) (h : Gate) :=
  (∃ j ∈ positions, val h ∈ primary (col j)) ∨
  ∃ j k, k ∈ F ∧ j ∈ usesAt F k ∧ weightAt F k = 1 ∧ Child h k ∧ seeAt j T = T

theorem recoverParent (q : Exact F T r) (m : h ∈ F) (e : 1 < weightAt F h)
    (s : j ∈ positions) (u : usedAt F j x) (l : x ∈ wires F)
    (z : seeAt j x = val h) : x = val h ∧ seeAt j T = T := by
  have c := q.contains m e
  have f : seeAt j T = T := by unfold seeAt at z ⊢;bv_decide
  refine ⟨?_,f⟩
  by_cases a : x ∈ stage F
  · have n : seeAt j x ≠ 0 := by rw [z];have := q.nz;bv_decide
    exact (Lens.intact s ((stageInfo q.valid.fr).2.2.1 _ a) n).symm.trans z
  have b := q.narrow _ s trivial _ l u a
  have y := q.nz
  unfold EitherZero Flow.rest at b;unfold seeAt at f b z;bv_decide

theorem cleanOnly (q : Exact F T r) (v : Oriented F T g i j)
    (u : t ∈ usesAt F g) (h : seeAt t T = T) : t = j := by
  have n := q.nz
  have a := v.2.2.2.2.2.1
  have cl := v.2.2.2.2.2.2
  have b : t ≠ i := by
    intro k;subst t;unfold Flow.rest seeAt at a;unfold seeAt at h;bv_decide
  by_cases l : t = j
  · exact l
  rcases q.orient v.1 u v.2.2.2.1 l with w|w
  · have x := w.1;unfold Flow.rest seeAt at x;unfold seeAt at h;bv_decide
  exact (q.nz (by rw [←w.1,Flow.rest,cl];simp)).elim

theorem cleanGate (q : Exact F T r) (m : h ∈ F) (e : 1 < weightAt F h)
    (n : k ∈ F) (u : j ∈ usesAt F k) (a : Takes (val h) (color seeAt j k)) :
    Child h k ∧ seeAt j T = T := by
  have s := (List.mem_filter.mp u).1
  obtain ⟨p1,p2⟩ := parents q.valid n
  obtain ⟨u1,u2⟩ := q.valid.closed _ n _ s (used u)
  rcases a with w|w
  · obtain ⟨y,c⟩ := recoverParent q m e s u1 p1 w.symm
    exact ⟨.inl y.symm,c⟩
  obtain ⟨y,c⟩ := recoverParent q m e s u2 p2 w.symm
  exact ⟨.inr y.symm,c⟩


end
end MC.Cut.Strip.Trail
