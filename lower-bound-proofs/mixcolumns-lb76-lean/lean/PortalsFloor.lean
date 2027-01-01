import PortalsLimit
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
variable {l : Nat}
theorem Profile.number (q : Profile F r s t D) : (Routes.shared F).length = repeats F := by
  suffices ∀ G : List Gate, G ⊆ F →
      (G.filter fun g => decide (0 < extraAt F g)).length = (G.map (extraAt F)).sum from
    this _ (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    intro s
    obtain ⟨m,w⟩ := List.cons_subset.mp s
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    by_cases l : 0 < extraAt F g
    · have z : 1 < weightAt F g := by unfold extraAt at l;omega
      have y : weightAt F g = 2 := by
        have := q.two m;have n := Lens.offStage z;rw [weightAt,retained,if_neg n] at z ⊢;omega
      rw [if_pos (decide_eq_true l),List.length_cons,ih w,extraAt,y];omega
    rw [if_neg (fun o => l (of_decide_eq_true o)),ih w];omega

/-- This estimate does not require an upper bound on the routed cost. -/
theorem Profile.floor (q : Profile F r s t D) :
    78 ≤ F.length ∧
    ((arrivals F r).length = 1 → 79 ≤ F.length) ∧
    (3 ≤ (arrivals F r).length → 79 ≤ F.length) ∧
    (F.length = 78 → (arrivals F r).length = 2 ∧ s = t ∧ total F r s t = 12 ∧
      ((r = 0 ∧ s = 2) ∨ (r = 2 ∧ s = 7))) := by
  obtain ⟨_,a,m⟩ := firstArrival q.ok q.focus
  have k := List.length_pos_of_mem m
  obtain ⟨x,⟨y,z⟩|⟨y,z|⟨l,b,u⟩⟩⟩ := q.exactPrice
  · exact ⟨by omega,by omega,by omega,by omega⟩
  · exact ⟨by omega,by omega,by omega,by omega⟩
  exact ⟨by omega,by omega,by omega,fun h => ⟨by omega,y,by omega,u⟩⟩

theorem by91 (p : Valid F) (l : routedCost F ≤ 91) (h : 0 < repeats F) :
    ∃ r s t D, Profile F r s t D ∧ (s ≠ t → (arrivals F r).length = 1) ∧
      (arrivals F r).length ≤ 3 ∧ (Routes.shared F).length = repeats F ∧
      (∀ g ∈ F, (usesAt F g).length ≤ 2) ∧
      (∀ a b, arrivals F r = [a,b] → signal F a = signal F b) ∧
      (∀ a b d, arrivals F r = [a,b,d] →
       (signal F a = signal F b ∧ signal F a = signal F d) ∨
       (signal F a ^^^ signal F b ^^^ signal F d = 0 ∧ ¬Forked F r)) := by
  obtain ⟨r,z,_⟩ := concentrated p h l
  obtain ⟨s,t,D,q,w⟩ := classify p l z
  obtain ⟨u,b⟩ := bounded p (firstArrival p z).1 l
  refine ⟨_,_,_,_,q,w,u,q.number,fun _ => q.two,fun _ _ => pairLaw p l,?_⟩
  intro a b' d e
  exact (tripleLaw p (b (by simp [e])) e).imp_right fun f => ⟨f,triangleNoFork p l e f⟩

theorem floor78 (p : Valid F) (l : routedCost F ≤ 91) : 78 ≤ F.length := by
  by_cases h : F.length ≤ 87
  · have := Lens.transfer p h
    obtain ⟨_,_,_,_,q,_⟩ := by91 p l (by omega)
    exact q.floor.1
  omega

theorem smallNeeds92 (p : Valid F) (h : F.length ≤ 77) :
    92 ≤ routedCost F ∧ 15 + Routes.absent F ≤ repeats F ∧
      (F.length = 76 → 16 + Routes.absent F ≤ repeats F) := by
  have u : 92 ≤ routedCost F := Nat.le_of_not_gt fun n => by
    have := floor78 p (by omega);omega
  have := Routes.balance F;omega

theorem common (p : Valid F) (f : affected F = [r])
    (e : ∀ a ∈ arrivals F r, ∀ b ∈ arrivals F r, signal F a = signal F b) :
    ∃ s t D, Profile F r s t D := by
  obtain ⟨_,a,m⟩ := firstArrival p f
  have k : ∃ s t, Fault F s t (EitherZero (signal F a)) := by
    by_cases v : signal F a ∈ stage F
    · obtain ⟨i,h⟩ := oneStage p v (arrival.mp m).2.2.2
      exact ⟨i,i,h⟩
    obtain ⟨u,l,b,_⟩ := importedValue p m v
    rw [u];exact twoStage p (arrival.mp m).1 (nonstage (arrival.mp m).2.1) l b
  obtain ⟨s,t,l⟩ := k
  exact ⟨s,t,_,p,f,l,fun _ v => .inr (e _ v a m)⟩

/-- A two-dimensional span of stage values in one stripe is also covered. -/
theorem planeCase (p : Valid F) (f : affected F = [r])
    (u : x ∈ stage F) (v : y ∈ stage F) (w : x ^^^ y ∈ stage F)
    (a : x ≠ 0) (b : y ≠ 0) (d : x ≠ y)
    (m : ∀ k ∈ arrivals F r, plane x y (signal F k)) : 78 ≤ F.length := by
  obtain ⟨s,k⟩ := planeFault p u v w a b (by bv_decide) (by bv_decide)
  exact (show Profile F r s s (plane x y) from ⟨p,f,k,m⟩).floor.1

end
end MC.Cut.Strip.Portals
