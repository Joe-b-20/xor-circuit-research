import TrailMasks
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

def Boundary (F : List Gate) :=
  PathCase F ∧ (targets F).length ≤ 1 ∧ 2 + absent F ≤ (hidden F).length ∧
  ∃ T r d, Exact F T r ∧ ExitAt F r T d ∧ weightAt F d.2 = 1 ∧
    ∃ L : List Gate, L.Nodup ∧ 2 + absent F ≤ L.length ∧
      ∀ k ∈ L, k ≠ d.2 ∧ ∃ h ∈ hidden F, Dedicated F T h k

theorem constrain (p : Valid F) (v : F.length ≤ 87) (w : repeats F ≤ absent F + 3) :
    F.length = 87 ∧ routedCost F = 90 ∧ repeats F = absent F + 3 ∧ Boundary F := by
  obtain ⟨a,b,c,f⟩ := threeNet p v w
  obtain ⟨T,r,_,_,_,_,d,q,_,_,z,u,_⟩ := f.2.2
  obtain ⟨L,n,k,l⟩ := realUses q z
  have := manyHidden q
  exact ⟨a,b,c,f,atMostOne q,by omega,T,r,d,q,z,u,L,n,by omega,l⟩

theorem twoTargets88 (p : Valid F) (w : repeats F ≤ absent F + 3)
    (e : 2 ≤ (targets F).length) : 88 ≤ F.length := by
  apply Nat.le_of_not_gt;intro n
  have := (constrain p (by omega) w).2.2.2.2.1
  omega

def Remaining (F : List Gate) :=
  Conditions F ∧ ((F.length = 87 ∧ routedCost F = 90 ∧ repeats F = absent F + 3 ∧ Boundary F)
    ∨ absent F + 4 ≤ repeats F)

theorem reduction (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.Sublist G ∧ wires G ⊆ wires F ∧ Remaining F := by
  obtain ⟨F,s,w,q⟩ := necessary h v
  refine ⟨F,s,w,q,?_⟩
  by_cases y : repeats F ≤ absent F + 3
  · exact .inl (constrain q.old.old.valid q.old.old.high y)
  exact .inr (by omega)

theorem optimalIff : MC.Optimal88 ↔ ¬∃ F, Remaining F := by
  constructor
  · rintro h ⟨F,a⟩
    exact goal.mp h ⟨F,a.1⟩
  intro n;refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,_,a⟩ := reduction h (by omega)
  exact n ⟨F,a⟩
#print axioms constrain
#print axioms reduction
#print axioms optimalIff

end
end MC.Cut.Strip.Trail
