import ArmOverlap

namespace MC.Family
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Demand
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
variable {F T G : List Gate} {t : Bool} {U : Word} {e a : Int}

def Bounds (t : Bool) (T : List Gate) (L : List Choice3) :=
  let m := mass (!t) T (Dual.combine t L)
  2*L.length ≤ m ∧ 4*L.length ≤ m + 2*Demand.overlaps t (L.map Prod.fst) ∧
    m ≤ 4*L.length

structure Tests (t : Bool) (F T : List Gate) : Prop where
  rows : ∃ L, L.map Prod.fst = repeated t F ∧
    (∀ w ∈ L, Dual.Valid t F w) ∧
    (∀ S, S ⊆ L → (S.map Prod.fst).Nodup → Bounds t T S)
  all : ∀ L, (L.map Prod.fst).Nodup → (∀ w ∈ L, Dual.Valid t F w) → Bounds t T L
  split : ∀ h k A B C D, Active t F h A B → Active t F k C D → Remote t h k →
    mass (!t) T (Dual.diff (test2 t A B) (test2 t C D)) = 8

theorem tests (p : Duality t F T U) : Tests t F T := by
  have get (H : Word) (u : H ⊆ repeated t F) :
      ∃ L : List Choice3, L.map Prod.fst = H ∧ ∀ w ∈ L, Dual.Valid t F w := by
    induction H with
    | nil => exact ⟨[],by simp⟩
    | cons h H ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp u
      obtain ⟨m,n⟩ := List.mem_filter.mp a
      obtain ⟨A,B,c⟩ := Dual.select p m (of_decide_eq_true n)
      obtain ⟨L,r,k⟩ := ih b
      refine ⟨(h,A,B)::L,by rw [List.map_cons,r],?_⟩
      intro w i
      rcases List.mem_cons.mp i with rfl|j
      · exact c
      · exact k _ j
  have boundAll (L : List Choice3) (n : (L.map Prod.fst).Nodup) (v : ∀ w ∈ L, Dual.Valid t F w) :
      Bounds t T L := ⟨expansion p L n v,combined p L n v⟩
  obtain ⟨L,r,k⟩ := get _ (List.Subset.refl _)
  exact ⟨⟨L,r,k,fun S u n => boundAll S n (fun w j => k w (u j))⟩,
    boundAll,fun _ _ _ _ _ _ => distanceEight p⟩

def Candidate88 (F T : List Gate) (e a : Int) :=
  Demand.Candidate88 F T e a ∧ Tests false F T ∧ Tests true T F
def Remaining76 (F T : List Gate) (e a : Int) :=
  Demand.Remaining76 F T e a ∧ Tests false F T ∧ Tests true T F

theorem below88 (hc : Computes G) (n : G.length ≤ 87) :
    ∃ F T e a, Candidate88 F T e a ∧ F.length ≤ G.length := by
  obtain ⟨F,T,e,a,p,l⟩ := Demand.below88 hc n
  obtain ⟨_,_,f,t⟩ := paired p.1.1.1.1.1
  exact ⟨F,T,e,a,⟨p,tests f,tests t⟩,l⟩

theorem frontier76 (hc : Computes G) (n : G.length ≤ 76) :
    ∃ F T e a, Remaining76 F T e a := by
  obtain ⟨F,T,e,a,p⟩ := Demand.frontier76 hc n
  obtain ⟨_,_,f,t⟩ := paired p.1.1.1.1.1
  exact ⟨F,T,e,a,p,tests f,tests t⟩

theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔ ¬ ∃ F T e a, Remaining76 F T e a := by
  constructor
  · rintro h ⟨F,T,e,a,p,_⟩
    exact Demand.criterion77.mp h ⟨F,T,e,a,p⟩
  intro no g h
  apply Nat.le_of_not_gt;intro m
  exact no (frontier76 h (by omega))

/-- This is a reduction. The nonexistence statement remains open. -/
theorem criterion88 : MC.Optimal88 ↔ ¬ ∃ F T e a, Candidate88 F T e a := by
  constructor
  · rintro h ⟨F,T,e,a,p,_⟩
    exact Demand.criterion88.mp h ⟨F,T,e,a,p⟩
  intro no
  refine ⟨upper88,?_⟩
  intro g h
  apply Nat.le_of_not_gt;intro m
  obtain ⟨F,T,e,a,p,_⟩ := below88 h (by omega)
  exact no ⟨F,T,e,a,p⟩
#print axioms MC.Family.criterion88
end MC.Family
