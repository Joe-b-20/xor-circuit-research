import ArmChain
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
variable {F T : List Gate} {t : Bool} {U : Word} {i : Nat} {e a : Int}

theorem nine (p : Duality t F T U) :
    9*((rich t F).length : Int) ≤ Rim.load t F := by
  have size : ∀ r ∈ fullRows (core t), uses (core t) r.2 = 9 := by
    cases t <;> native_decide
  have u : cost t (rich t F) (core t) = 9*(rich t F).length := by
    have v : ∀ h ∈ rich t F, uses (core t) (bucket t h) = 9 := by
      intro h m
      have f := Lane.active m
      have out := size (h,bucket t h) (fullSpec ((repLimit p.ok.1 p.fr f.1).2 f.2)).1
      exact out
    unfold cost
    generalize rich t F = H at v ⊢
    induction H with
    | nil => simp
    | cons h H ih =>
      rw [List.map_cons,List.sum_cons,v h (by simp),ih (fun x m => v x (List.mem_cons_of_mem _ m)),
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [exchange] at u
  have c (B : Word) : ((B.map (need t (rich t F))).sum : Int) ≤ visits (F.flatMap eqn) B := by
    unfold visits
    induction B with
    | nil => simp
    | cons x B ih =>
      have b := bound p x
      unfold degreeAt at b
      simp only [List.map_cons,List.sum_cons]
      omega
  have j := c (core t)
  rw [u] at j
  unfold Rim.load
  omega

theorem adjacent (p : Duality t F T U) (n : overflowAt t F ≤ 1) (i : Nat) (hi : i < 8) :
    pop t F i + pop t F (nextSite t i) ≤ 3 := by
  have m := inputBudget p hi
  have v := (perPosition p i).1
  omega

theorem forwardCap (p : Duality false F T U) (n : overflowAt false F ≤ 1) :
    (rich false F).length ≤ 8 := by
  have a : pop false F 5 + pop false F 6 ≤ 3 := adjacent p n 5 (by decide)
  have b : pop false F 7 + pop false F 0 ≤ 3 := adjacent p n 7 (by decide)
  have c := (perPosition p 2).1
  rw [← sumPop p]
  simp only [sites,Bool.false_eq_true,if_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem at76 (s : Stable F T e a) (n : F.length = 76) :
    (rich false F).length ≤ 8 ∧ (rich true T).length ≤ 10 := by
  obtain ⟨_,_,p,q⟩ := paired s
  have r := (Island.ordinaryCount s n).2.1
  have u := Island.transpose96 s n
  have w := nine q
  exact ⟨forwardCap p (by omega),by omega⟩
#print axioms MC.Demand.at76
end MC.Demand
