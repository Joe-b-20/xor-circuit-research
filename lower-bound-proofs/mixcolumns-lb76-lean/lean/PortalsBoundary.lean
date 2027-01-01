import PortalsBalance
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

def SplitCase (F : List Gate) :=
  (affected F).length = 2 ∧ ∀ r ∈ affected F,
    Corridor F r ∧ (arrivals F r).length = 2 ∧
    ∃ T ∈ stage F, T ≠ 0 ∧ ∀ a ∈ arrivals F r, signal F a = T

def OneCase (F : List Gate) :=
  ∃ r, affected F = [r] ∧ 2 ≤ (arrivals F r).length ∧ (arrivals F r).length ≤ 4 ∧
    (∃ a ∈ arrivals F r, ∃ b ∈ arrivals F r, signal F a ≠ signal F b) ∧
    (∀ a b d, arrivals F r = [a,b,d] →
      Isolates F r ∨ ∃ k ∈ arrivals F r, signal F k ∉ stage F) ∧
    (∀ a b d e, arrivals F r = [a,b,d,e] →
      (∀ k ∈ arrivals F r, signal F k ∈ stage F) ∧
      signal F a ^^^ signal F b ^^^ signal F d ^^^ signal F e = 0)

theorem frontier92 (p : Valid F) (l : F.length ≤ 77) (v : routedCost F ≤ 92) :
    routedCost F = 92 ∧ (SplitCase F ∨ OneCase F) := by
  have u := (smallNeeds92 p l).1
  have h := Lens.spread p
  have := Lens.transfer p (by omega)
  have m := Lens.anyBad p (by omega)
  refine ⟨by omega,?_⟩
  by_cases z : (affected F).length = 2
  · exact .inl ⟨z,fun _ => saturated p (by omega)⟩
  have n : ∃ r, affected F = [r] := by
    generalize affected F = L at h m z ⊢
    cases L with
    | nil => contradiction
    | cons r L =>
      simp only [List.length_cons] at h z
      have a : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨r,by rw [a]⟩
  obtain ⟨r,f⟩ := n
  obtain ⟨a,x,b,y,d,_⟩ := (escape p l).2.2.2.2 _ f
  have k : 2 ≤ (arrivals F r).length := by
    have ne : a ≠ b := fun e => d (e ▸ rfl)
    exact subLen (show [a,b].Nodup by simp [ne]) (show [a,b] ⊆ arrivals F r by simp [x,y])
  have w := dueHere p (firstArrival p f).1
  have g : (arrivals F r).length ≤ 4 := by unfold due bandCost at w;omega
  refine .inr ⟨_,f,k,g,⟨a,x,b,y,d⟩,?_,fun _ _ _ _ => singleFour p v f l⟩
  intro a b d e
  by_cases n : Isolates F r
  · exact .inl n
  right;apply Classical.byContradiction;intro o
  have st (i) (m : i ∈ arrivals F r) : signal F i ∈ stage F :=
    Classical.byContradiction fun q => o ⟨i,m,q⟩
  rcases tripleLaw p n e with ⟨l1,l2⟩|l3
  · obtain ⟨s,t,D,q⟩ := common p f (by simp [e,←l1,←l2])
    have := q.floor.1;omega
  have ma : a ∈ arrivals F r := by simp [e]
  have mb : b ∈ arrivals F r := by simp [e]
  have md : d ∈ arrivals F r := by simp [e]
  have nz : signal F d ≠ 0 := (arrival.mp md).2.2.2
  have k := planeCase p f (st _ ma) (st _ mb)
    (by rw [show signal F a ^^^ signal F b = signal F d from by bv_decide];exact st _ md)
    (arrival.mp ma).2.2.2 (arrival.mp mb).2.2.2 (by bv_decide)
    (by simp [e,plane];bv_decide)
  omega

structure Remaining (F : List Gate) : Prop where
  base : Candidate F
  edge92 : F.length ≤ 77 → routedCost F ≤ 92 → SplitCase F ∨ OneCase F
  tight : routedCost F ≤ 88 + 2 * (affected F).length →
    ∀ r ∈ affected F, Corridor F r ∧ (arrivals F r).length = 2 ∧
      ∃ T ∈ stage F, T ≠ 0 ∧ ∀ a ∈ arrivals F r, signal F a = T

theorem completeReduction (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Remaining F := by
  obtain ⟨F,m,c⟩ := reduction h v
  have p := c.old.old.1.old.old.valid
  exact ⟨F,m,c,fun l z => (frontier92 p l z).2,fun w _ => saturated p w⟩

theorem goal : MC.Optimal88 ↔ ¬∃ F, Remaining F := by
  constructor
  · rintro h ⟨F,a⟩
    exact optimalIff.mp h ⟨F,a.base⟩
  intro n;refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,a⟩ := completeReduction h (by omega)
  exact n ⟨F,a⟩

end
end MC.Cut.Strip.Portals
