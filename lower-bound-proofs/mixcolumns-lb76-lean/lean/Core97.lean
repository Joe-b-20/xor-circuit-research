import CoreContradiction
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Matching MC.Rim
set_option maxHeartbeats 5200000
variable {F T gs : List Gate} {e a : Int}

/-- A selected pair of shortest programs of length 76 cannot have 97
transpose occurrences, regardless of its forward occurrence count. -/
theorem transpose96 (p : Stable F T e a) (n : F.length = 76) : Rim.load true T ≤ 96 := by
  have hi := (Peak.symmetric p n).2.2.2.1
  apply Int.le_of_not_gt
  intro w
  exact noTop (Bridge.top p n (by omega)) (p.sameLength.symm ▸ p.minimum)

def threePairs : List (Int × Int) := [(96,96), (97,95), (97,96)]

/-- All but at most one matched pair have total degree three. -/
theorem ordinaryCount (p : Stable F T e a) (n : F.length = 76) :
    (Rim.load false F,Rim.load true T) ∈ threePairs ∧
    overflowAt false F + overflowAt true T ≤ 1 ∧
    (regular F T).length + (overflowAt false F + overflowAt true T) = 64 ∧
    (∀ v ∈ boundaryPairs, jointDegree F T v = 3 ∨ jointDegree F T v = 4) := by
  obtain ⟨_,r,u,_,w,_⟩ := Peak.symmetric p n
  have t := transpose96 p n
  have b : overflowAt false F + overflowAt true T ≤ 1 := by omega
  have k := (Matching.counts p).2
  have z : (boundaryPairs.map (lost F T)).sum ≤ 1 := k ▸ b
  have aux (L : Board) (s : L ⊆ boundaryPairs) (l : (L.map (lost F T)).sum ≤ 1) :
      (L.filter fun v => jointDegree F T v == 3).length + (L.map (lost F T)).sum = L.length ∧
      (∀ v ∈ L, jointDegree F T v = 3 ∨ jointDegree F T v = 4) := by
    induction L with
    | nil => simp
    | cons v L ih =>
      obtain ⟨m,q⟩ := List.cons_subset.mp s
      rw [List.map_cons,List.sum_cons] at l
      obtain ⟨x,y⟩ := ih q (by omega)
      have j : 3 ≤ jointDegree F T v := (Matching.pairing p m).2.2
      have d : jointDegree F T v = 3 ∨ jointDegree F T v = 4 := by
        rw [show lost F T v = jointDegree F T v - 3 from rfl] at l;omega
      refine ⟨?_,fun _ i => (List.mem_cons.mp i).elim (fun e => e.symm ▸ d) (y _)⟩
      rw [List.filter_cons,List.map_cons,List.sum_cons,List.length_cons]
      rw [show lost F T v = jointDegree F T v - 3 from rfl]
      split <;> simp only [beq_iff_eq,List.length_cons] at * <;> omega
  obtain ⟨i,j⟩ := aux _ (List.Subset.refl _) z
  rw [data.2.2.1,← k] at i
  refine ⟨?_,b,i,j⟩
  simp only [threePairs,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
  omega

def At76 (F T : List Gate) : Prop :=
  (Rim.load false F,Rim.load true T) ∈ threePairs ∧
  overflowAt false F + overflowAt true T ≤ 1 ∧
  (regular F T).length + (overflowAt false F + overflowAt true T) = 64 ∧
  (∀ v ∈ boundaryPairs, jointDegree F T v = 3 ∨ jointDegree F T v = 4)

def Remaining76 (F T : List Gate) (e a : Int) : Prop :=
  Peak.Remaining F T e a ∧ Bridge.AcrossSizes T ∧ At76 F T

theorem frontier76 (hc : Computes gs) (n : gs.length ≤ 76) :
    ∃ F T e a, Remaining76 F T e a := by
  obtain ⟨F,T,e,a,p,k,_⟩ := Bridge.frontier76 hc n
  exact ⟨F,T,e,a,p,k,ordinaryCount p.1 p.2.1⟩

theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔ ¬ ∃ F T e a, Remaining76 F T e a := by
  constructor
  · rintro k ⟨F,T,e,a,p,_⟩
    exact Peak.criterion77.mp k ⟨F,T,e,a,p⟩
  intro no gs hc
  apply Nat.le_of_not_gt;intro s
  exact no (frontier76 hc (by omega))

def Candidate88 (F T : List Gate) (e a : Int) : Prop :=
  Peak.Candidate F T e a ∧ Bridge.AcrossSizes T ∧ (F.length = 76 → At76 F T)

theorem below88 (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Candidate88 F T e a ∧ F.length ≤ gs.length := by
  obtain ⟨F,T,e,a,⟨p,k,_⟩,u⟩ := Bridge.below88 hc n
  exact ⟨F,T,e,a,⟨p,k,ordinaryCount p.1⟩,u⟩

/-- The right-hand side is the outstanding nonexistence problem. -/
theorem criterion88 :
    MC.Optimal88 ↔ ¬ ∃ F T e a, Candidate88 F T e a := by
  constructor
  · rintro k ⟨F,T,e,a,p,_⟩
    exact Peak.criterion88.mp k.2 ⟨F,T,e,a,p⟩
  intro no
  refine ⟨upper88,?_⟩
  intro gs hc
  apply Nat.le_of_not_gt;intro s
  obtain ⟨F,T,e,a,k,_⟩ := below88 hc (by omega)
  exact no ⟨F,T,e,a,k⟩
#print axioms MC.Island.transpose96
#print axioms MC.Island.frontier76
#print axioms MC.Island.criterion77
#print axioms MC.Island.criterion88
end MC.Island
