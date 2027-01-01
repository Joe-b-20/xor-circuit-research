import Six76
namespace MC.Peak
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Matching
noncomputable section
open Classical
set_option maxHeartbeats 3600000
variable {gs : List Gate}

/-- Uniform for all sizes. Holes are counted in both directions. -/
theorem gapRank (ok : Run true gs) (fr : Fresh gs) (s : Nat) (le : s ≤ 3)
    (near : ∀ x ∈ wires gs, oddMask x = false → Near x 4)
    (blocks : ∀ h ∈ shadow gs, s ≤ uCount true gs h) :
    6*s ≤ (gaps gs).length := by
  apply Nat.le_of_not_gt
  intro bad
  have a : Region gs := by
    refine ⟨ok,fr,near,?_,?_⟩
    · intro h i
      have := blocks h i
      omega
    intro h i y j _
    have := blocks h i
    have := blocks y j
    omega
  obtain ⟨x,y,z,A,B,C,p,q,r,d,k⟩ := three a
  have lo {v L} (m : Invoice gs v L) : 2*s ≤ L.length := by
    rcases m.size with n|⟨h,i,u,_⟩
    · omega
    have := blocks h i
    omega
  have := lo p
  have := lo q
  have := lo r
  have t := subLen d k
  rw [List.length_append,List.length_append] at t
  omega

theorem pairBound (ok : Run true gs) (fr : Fresh gs)
    (all : (far gs).length = 0) (s : Nat) (le : s ≤ 3)
    (blocks : ∀ h ∈ shadow gs, s ≤ uCount true gs h) :
    let q := (absent true gs).length
    (usedPairs true gs (helpers true gs)).length + 6*s ≤ q*(q-1) := by
  have r := gapRank ok fr s le (by
    intro x i o
    apply Classical.byContradiction
    intro k
    have n : x ∉ listed true gs := fun m => k ((pair m).le (by decide))
    have j : x ∈ far gs := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨evenMem true i o,
      by simp [n]⟩,by simp [k]⟩
    have := List.length_pos_of_mem j
    omega) blocks
  have := Dense.holeCount ok.1 fr true
  unfold gaps at r
  dsimp only
  omega

/-- A necessary condition for a selected pair of any size below 88. -/
def Candidate (F T : List Gate) (e a : Int) : Prop :=
  Stable F T e a ∧ 76 ≤ F.length ∧ F.length ≤ 87 ∧
  (singles false F).length + (singles true T).length = 64 ∧
  Separated false F ∧ Separated true T ∧
  3 + ((far T).length : Int) ≤ Y T + HH true T + ((shadow T).length : Int) * (far T).length ∧
  ((far T).length = 0 → ∀ s : Nat, s ≤ 3 → (∀ h ∈ shadow T, s ≤ uCount true T h) →
    (usedPairs true T (helpers true T)).length + 6*s ≤
      (absent true T).length * ((absent true T).length-1)) ∧
  (F.length = 76 → Remaining F T e a)

theorem below88 (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Candidate F T e a ∧ F.length ≤ gs.length := by
  obtain ⟨F,T,e,a,p,u,v,k,f,t,_⟩ := Dense.below88 hc n
  have fr := freshLeast p.dual (p.sameLength.symm ▸ p.minimum)
  refine ⟨F,T,e,a,⟨p,u,by omega,k,f,t,strongCut p.dual fr,pairBound p.dual fr,?_⟩,v⟩
  intro h
  obtain ⟨w,b,d,l,r,m,j⟩ := summary76 p h
  exact ⟨p,h,p.sameLength.trans h,w,(symmetric p h).2.2.2.2.2,m,j,b,d,l,r,k,f,t⟩

theorem criterion88 :
    (∀ gs, Computes gs → 88 ≤ gs.length) ↔ ¬ ∃ F T e a, Candidate F T e a := by
  constructor
  · rintro k ⟨F,T,e,a,p,_,u,_⟩
    have := k F ⟨p.forward.1,fun _ m => p.forward.2 (List.mem_append.mpr (.inr m))⟩
    omega
  intro no gs hc
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨F,T,e,a,c,_⟩ := below88 hc (by omega)
  exact no ⟨F,T,e,a,c⟩
end
#print axioms MC.Peak.gapRank
#print axioms MC.Peak.below88
#print axioms MC.Peak.criterion88
end MC.Peak
