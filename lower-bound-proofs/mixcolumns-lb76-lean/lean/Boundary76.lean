import Frontier76
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Matching
set_option maxHeartbeats 4500000
variable {F T gs : List Gate} {e a : Int}

def ten : List (Int × Int) :=
  [(94,98), (95,97), (96,96), (97,95),
   (95,98), (96,97), (97,96),
   (96,98), (97,97), (97,98)]

theorem inTen {x y : Int} (l : 94 ≤ x) (r : x ≤ 97) (u : 95 ≤ y) (v : y ≤ 98)
    (m : 192 ≤ x+y) : (x,y) ∈ ten := by
  have a : x = 94 ∨ x = 95 ∨ x = 96 ∨ x = 97 := by omega
  have b : y = 95 ∨ y = 96 ∨ y = 97 ∨ y = 98 := by omega
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;> first | decide | omega

def regular (F T : List Gate) :=
  boundaryPairs.filter fun p => jointDegree F T p == 3

theorem summary76 (p : Stable F T e a) (n : F.length = 76) :
    (load false F, load true T) ∈ ten ∧
    31 ≤ (singles false F).length ∧ (singles false F).length ≤ 34 ∧
    30 ≤ (singles true T).length ∧ (singles true T).length ≤ 33 ∧
    61 ≤ (regular F T).length ∧
    (∀ v ∈ regular F T, ordinary F T v) := by
  obtain ⟨l,r,u,v,w,_⟩ := triangle p n
  obtain ⟨i,j⟩ := counts p
  have b := singlesBill p.forward (freshLeast p.forward p.minimum) (by
    intro x m
    rw [← data.1] at m
    obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
    exact (pairing p k).1)
  have c : load false F = (F.length : Int) + X F - score false F :=
    volume p.forward (freshLeast p.forward p.minimum)
  have bound (V : Board) :
      V.length ≤ (V.filter fun z => jointDegree F T z == 3).length + (V.map (lost F T)).sum ∨
      ∃ z ∈ V, jointDegree F T z < 3 := by
    induction V with
    | nil => simp
    | cons z V ih =>
      rcases ih with h|⟨y,k,t⟩
      · by_cases q : jointDegree F T z < 3
        · exact .inr ⟨z,List.mem_cons_self,q⟩
        left
        rw [List.filter_cons,List.map_cons,List.sum_cons,List.length_cons]
        simp only [beq_iff_eq,lost] at h ⊢
        split <;> (try simp only [List.length_cons]) <;> omega
      exact .inr ⟨y,List.mem_cons_of_mem _ k,t⟩
  have m := (bound boundaryPairs).resolve_right (by
    rintro ⟨z,m,k⟩
    exact Nat.not_lt_of_le (pairing p m).2.2 k)
  rw [data.2.2.1,← j] at m
  change 64 ≤ (regular F T).length + _ at m
  have := pressureThree p n
  refine ⟨?_,by omega,by omega,by omega,by omega,by omega,?_⟩
  · exact inTen l r u v (by omega)
  intro z mz
  obtain ⟨q,t⟩ := List.mem_filter.mp mz
  have k := exactOne p q
  rw [beq_iff_eq,jointDegree] at t
  unfold ordinary
  omega

/-- The ten count pairs give an exact reduction of the next gate bound.
    Membership in the table is only a necessary condition for existence. -/
theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔
    ¬ ∃ F T e a, Stable F T e a ∧ F.length = 76 ∧
      (load false F,load true T) ∈ ten ∧ 61 ≤ (regular F T).length ∧
      Separated false F ∧ Separated true T ∧
      overflowAt false F + overflowAt true T ≤ 3 := by
  constructor
  · rintro k ⟨F,T,e,a,p,n,_⟩
    have := k F ⟨p.forward.1,fun _ m => p.forward.2 (List.mem_append.mpr (.inr m))⟩
    omega
  intro no gs hc
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨F,T,e,a,p,n,_,d,_,_,_,_,_,_,f,t,_⟩ := frontier hc (by omega)
  obtain ⟨w,_,_,_,_,r,_⟩ := summary76 p n
  exact no ⟨F,T,e,a,p,n,w,r,f,t,d⟩
#print axioms MC.Rim.summary76
#print axioms MC.Rim.criterion77
end MC.Rim
