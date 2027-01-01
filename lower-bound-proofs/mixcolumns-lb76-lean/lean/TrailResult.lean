import TrailOwners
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

/-- All three-charge deficit blocks must pass this test, regardless of
the total number of repeats elsewhere in the program. -/
def Corridor (F : List Gate) (r : Nat) :=
  ∃ T i h j k d, Channel F (atBlock r) T i h j k ∧ ¬Forked F r ∧ ExitAt F r T d ∧
    ∀ t a, Mark F t a → block a.1 = r → Track F t d a

theorem bottleneck (p : Valid F) (l : F.length ≤ 87) :
    ∃ r ∈ affected F, Shortage F r ∧ Hard F r ∧
      (4 ≤ frequency F r ∨ (frequency F r = 3 ∧ Corridor F r)) := by
  obtain ⟨r,m,u,w,k,b⟩ := deficit p l
  refine ⟨r,m,u,w,?_⟩
  by_cases y : 4 ≤ frequency F r
  · exact .inl y
  have e : frequency F r = 3 := by omega
  obtain ⟨_,⟨T,i,h,j,g,q⟩,n⟩ := b e
  obtain ⟨d,z⟩ := singleExit p q n
  exact .inr ⟨e,T,i,h,j,g,d,q,n,z,fun _ _ => runsToExit p z⟩

def PathCase (F : List Gate) :=
  NoFork F ∧ Linearity F ∧
    ∃ T r i h j k d, Exact F T r ∧ Channel F (atBlock r) T i h j k ∧ TreeLaw F T h k ∧
      ExitAt F r T d ∧ weightAt F d.2 = 1 ∧ Owners F T d ∧
      (∀ t a, Mark F t a → Track F t d a) ∧
      (∀ g ∈ F, 1 < weightAt F g → ∃ j l, Oriented F T g j l) ∧
      (starts F).length ≤ 2 ∧ (Routes.shared F).length = repeats F

theorem paths (p : Valid F) (l : routedCost F ≤ 90) (a : 0 < repeats F) :
    PathCase F := by
  obtain ⟨T,r,i,h,j,k,q,c,w⟩ := forest p l a
  have b := matchingChannel q c
  have f : ¬Forked F r := by rintro ⟨t,u,_,y⟩;have := forkPrice p y;omega
  obtain ⟨d,z⟩ := singleExit p b f
  exact ⟨noFork p l,lines q,T,r,i,h,j,k,d,q,b,w,z,exitOrdinary q z,owners q z,
    fun _ _ e => runsToExit p z e (regionMark q e),fun _ => orient q,fewRoots q w,q.number⟩

theorem threeNet (p : Valid F) (s : F.length ≤ 87) (v : repeats F ≤ absent F + 3) :
    F.length = 87 ∧ routedCost F = 90 ∧ repeats F = absent F + 3 ∧ PathCase F := by
  obtain ⟨l,c,b,_⟩ := Flow.netThree p s v
  exact ⟨l,c,b,paths p (by omega) (by omega)⟩

structure Conditions (F : List Gate) : Prop where
  old : Flow.Conditions F
  blockPrice : 88 + 2*(affected F).length + (branchBlocks F).length + absent F ≤ F.length + repeats F
  hardBlock : ∃ r ∈ affected F, Shortage F r ∧ Hard F r ∧
    (4 ≤ frequency F r ∨ (frequency F r = 3 ∧ Corridor F r))
  alternatives : (F.length = 87 ∧ routedCost F = 90 ∧ repeats F = absent F + 3 ∧ PathCase F) ∨
    absent F + 4 ≤ repeats F

theorem necessary (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.Sublist G ∧ wires G ⊆ wires F ∧ Conditions F := by
  obtain ⟨F,s,w,b⟩ := Flow.necessary h v
  have p := b.old.valid
  have a := b.old.high
  have := pressure p;have := Routes.balance F
  refine ⟨F,s,w,b,by omega,bottleneck p a,?_⟩
  by_cases k : repeats F ≤ absent F + 3
  · exact .inl (threeNet p a k)
  exact .inr (by omega)

theorem goal : MC.Optimal88 ↔ ¬∃ F, Conditions F := by
  constructor
  · rintro h ⟨F,a⟩
    exact Flow.goal.mp h ⟨F,a.old⟩
  intro n;refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,_,a⟩ := necessary h (by omega)
  exact n ⟨F,a⟩
#print axioms paths
#print axioms necessary
#print axioms goal

end
end MC.Cut.Strip.Trail
