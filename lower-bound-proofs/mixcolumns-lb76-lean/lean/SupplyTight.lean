import SupplyFive
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {G F : List Gate} {x : Mask} {i : Nat}
noncomputable section
open Classical

theorem getFive (p : Valid F) (m : delta F 4 ≤ 1 ∨ delta F 4 = 2 ∧ near F 4) :
    Supply.five (available3 F) := by
  obtain ⟨Q,w,o,k⟩ := insideRun p (j:=4) (by decide)
  refine Supply.fiveFrom w o (stageInfo p.fr).2.2.1 ?_
    ?_ ?_ m
  · intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact .inr (by simp)
    have y := (boxInfo (stage F) 4 F).2.1
    rw [if_pos (by decide)] at y
    exact y _ (List.mem_filter.mp t).1
  · intro x v _
    rcases List.mem_cons.mp v with rfl|v
    · exact List.mem_append.mpr (.inr List.mem_cons_self)
    obtain ⟨b,y⟩ := List.mem_filter.mp v
    refine from3 p (List.Subset.refl _) ?_ (.inl (borrowed (i:=3) (.inr rfl) b y))
    rcases (boxInfo (stage F) 4 F).2.2 _ b with h|⟨g,h,rfl,_⟩
    · exact (stageInfo p.fr).2.1 h
    exact tailVal (List.mem_map_of_mem h)
  rw [delta,show billAt 4 = 14 by decide,feeAt,if_pos (by decide),if_pos (by decide),
    (budgets _).2.2.1,Nat.add_zero,k]
  omega


theorem basicBill (p : Valid F) :
    13 ≤ (circuit3 F).length ∧ L Kind.step (W F 2) ≤ toll F 3 := by
  obtain ⟨w,o⟩ := run3 p
  have x := Supply.thirteen w o (basic3 p)
  have := len3 p
  exact ⟨x,by omega⟩

theorem forceExtra (p : Valid F)
    (m : delta F 4 ≤ 1 ∨ delta F 4 = 2 ∧ near F 4) (t : toll F 3 = 0) :
    ¬Right.narrow (W F 7) ∧ 0 < L Kind.step (W F 7) := by
  have a := (basicBill p).2
  have n := len3 p
  obtain ⟨w,o⟩ := run3 p
  have q : ¬Right.narrow (W F 7) := by
    intro v
    have e : Supply.small (store3 F) 7 := by
      apply Supply.limited v
      intro x m
      have y := booked 7 (included3 p m)
      rw [Back.bookUnit] at y
      exact y
    have y := Supply.exclude w o (basic3 p) e (few p (i:=2) (by omega))
      List.mem_cons_self (getFive p m)
    omega
  exact ⟨q,Nat.lt_of_not_ge fun v => q (narrowStep _ (by omega))⟩

theorem wideHigh (p : Valid F) (c : routedCost F = 87) (t : toll F 3 = 0) :
    delta F 4 = 1 ∧ ¬near F 4 ∧ ¬Right.narrow (W F 7) ∧ 0 < L Kind.step (W F 7) ∧
      ((leftSide F = 3 ∧ tailCost F = 0) ∨
        (leftSide F = 2 ∧ toll F 0 = 0 ∧ tailCost F = 1 ∧ Joint.margin F 7 = 1)) := by
  obtain ⟨_,h⟩ := classify87 p c
  rcases h with m|m
  · obtain ⟨n,v⟩ := forceExtra p (.inl (by rw [m.1];omega)) t
    refine ⟨m.1,m.2.1,n,v,?_⟩
    rcases m.2.2 with ⟨l,k⟩|⟨l,_,_,k⟩
    · have e : leftSide F = 2 := by rcases k with k|k <;> omega
      have y : toll F 0 = 0 := by
        by_cases y : toll F 0 = 0
        · exact y
        have b : toll F 1 = Joint.margin F 1 + delta F 1 := rfl
        unfold leftSide at e
        have q : delta F 1 = 0 ∨ near F 1 := by
          by_cases a : delta F 1 = 0
          · exact .inl a
          exact .inr (down1 p (by omega) (by omega) (atThree p t (by omega)))
        have := leftBill p (by omega) q
        omega
      have z : Joint.margin F 7 ≠ 0 := fun d => by have := cheapHigh p y d;omega
      have a : toll F 7 = Joint.margin F 7 + delta F 7 := rfl
      exact .inr ⟨e,y,l,by unfold tailCost at l;omega⟩
    exact .inl ⟨by rcases k with k|k <;> omega,l⟩
  have := (forceExtra p (.inr ⟨m.1,m.2.1⟩) t).2
  have u := (show ∀ x ∈ Back.nearSet, L Kind.step x = 0 by native_decide) _ m.2.2.2.1
  omega

theorem oneOrTwo (p : Valid F) (c : routedCost F = 87) :
    ¬Funded F ∧ ((One F ∧ (toll F 3 = 1 ∨
      (toll F 3 = 0 ∧ ¬Right.narrow (W F 7) ∧ 0 < L Kind.step (W F 7)))) ∨
    (Two F ∧ leftSide F = 1 ∧ toll F 3 = 1 ∧ delta F 1 = 1 ∧ ¬near F 2)) := by
  obtain ⟨k,h⟩ := classify87 p c
  refine ⟨k,?_⟩
  rcases h with m|m
  · left
    refine ⟨m,?_⟩
    by_cases e : toll F 3 = 0
    · have a := wideHigh p c e
      exact .inr ⟨e,a.2.2.1,a.2.2.2.1⟩
    left
    rcases m.2.2 with ⟨_,b|b⟩|⟨_,_,_,b|b⟩ <;> omega
  right
  refine ⟨m,?_⟩
  rcases m.2.2.2.2 with b|b
  · exact ⟨b.1,b.2.1,(smallLeft p b.1).2.2.1,b.2.2⟩
  have y := (wideHigh p c b.2).1
  have := m.1
  omega
#print axioms wideHigh
#print axioms oneOrTwo
end
end MC.Cut.Strip.Routes
