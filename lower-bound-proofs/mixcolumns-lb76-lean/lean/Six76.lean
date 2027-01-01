import PeakEnd
namespace MC.Peak
open MC.Short MC.Sharing MC.Reverse MC.Matching MC.Rim
set_option maxHeartbeats 5000000
variable {F T gs : List Gate} {e a : Int}

theorem symmetric (p : Stable F T e a) (n : F.length = 76) :
    95 ≤ Rim.load false F ∧ Rim.load false F ≤ 97 ∧
    95 ≤ Rim.load true T ∧ Rim.load true T ≤ 97 ∧
    Rim.load false F + Rim.load true T = 192 + (overflowAt false F + overflowAt true T : Nat) ∧
    overflowAt false F + overflowAt true T ≤ 2 := by
  have m := p.sameLength.trans n
  have fr := freshLeast p.dual (p.sameLength.symm ▸ p.minimum)
  have i := Matching.volume p.forward (freshLeast p.forward p.minimum)
  have j := Matching.volume p.dual fr
  have u := Rim.ceiling p n
  have v := (Ten.reverseLimits p n).2.1
  have t : X T ≤ score true T + 21 := by
    apply Int.le_of_not_gt
    intro k
    have := Peak.ceiling p.dual fr m (by omega)
    omega
  have w := (Rim.triangle p n).2.2.2.2.1
  unfold Rim.load at *
  omega

def six : List (Int × Int) :=
  [(95,97), (96,96), (97,95), (96,97), (97,96), (97,97)]

theorem inSix {x y : Int} (l : 95 ≤ x) (r : x ≤ 97) (u : 95 ≤ y) (v : y ≤ 97)
    (m : 192 ≤ x+y) : (x,y) ∈ six := by
  have a : x = 95 ∨ x = 96 ∨ x = 97 := by omega
  have b : y = 95 ∨ y = 96 ∨ y = 97 := by omega
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> first | decide | omega

theorem summary76 (p : Stable F T e a) (n : F.length = 76) :
    (Rim.load false F, Rim.load true T) ∈ six ∧
    31 ≤ (singles false F).length ∧ (singles false F).length ≤ 33 ∧
    31 ≤ (singles true T).length ∧ (singles true T).length ≤ 33 ∧
    62 ≤ (regular F T).length ∧
    (∀ v ∈ regular F T, ordinary F T v) := by
  obtain ⟨l,r,u,v,w,_⟩ := symmetric p n
  obtain ⟨i,j⟩ := counts p
  have b := singlesBill p.forward (freshLeast p.forward p.minimum) (by
    intro x m
    rw [← data.1] at m
    obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
    exact (pairing p k).1)
  have c : Rim.load false F = (F.length : Int) + X F - score false F :=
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
  have := (symmetric p n).2.2.2.2.2
  refine ⟨?_,by omega,by omega,by omega,by omega,by omega,?_⟩
  · exact inSix l r u v (by omega)
  intro z mz
  obtain ⟨q,t⟩ := List.mem_filter.mp mz
  have k := exactOne p q
  rw [beq_iff_eq,jointDegree] at t
  unfold ordinary
  omega

def Remaining (F T : List Gate) (e a : Int) : Prop :=
  Stable F T e a ∧ F.length = 76 ∧ T.length = 76 ∧
  (Rim.load false F,Rim.load true T) ∈ six ∧ overflowAt false F + overflowAt true T ≤ 2 ∧
  62 ≤ (regular F T).length ∧ (∀ v ∈ regular F T, ordinary F T v) ∧
  31 ≤ (singles false F).length ∧ (singles false F).length ≤ 33 ∧
  31 ≤ (singles true T).length ∧ (singles true T).length ≤ 33 ∧
  (singles false F).length + (singles true T).length = 64 ∧
  Separated false F ∧ Separated true T

theorem frontier (hc : Computes gs) (n : gs.length ≤ 76) :
    ∃ F T e a, Remaining F T e a := by
  obtain ⟨F,T,e,a,p,u,v,_,_,_,_,_,_,k,f,t,_⟩ := Rim.frontier hc n
  obtain ⟨w,b,d,l,r,h,j⟩ := summary76 p u
  exact ⟨F,T,e,a,p,u,v,w,(symmetric p u).2.2.2.2.2,h,j,b,d,l,r,k,f,t⟩

theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔ ¬ ∃ F T e a, Remaining F T e a := by
  constructor
  · rintro k ⟨F,T,e,a,p,n,_⟩
    have := k F ⟨p.forward.1,fun _ m => p.forward.2 (List.mem_append.mpr (.inr m))⟩
    omega
  intro no gs hc
  apply Nat.le_of_not_gt
  intro l
  exact no (frontier hc (by omega))
#print axioms MC.Peak.frontier
#print axioms MC.Peak.criterion77
end MC.Peak
