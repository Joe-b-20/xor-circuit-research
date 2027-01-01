import SupplyFeed
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable {G F : List Gate} {x : Mask} {i : Nat}
noncomputable section
open Classical

def Funded (F : List Gate) := Supply.finish (available3 F) (delta F 4)

theorem automatic (p : Valid F) (m : delta F 4 = 0 ∨ delta F 4 = 1 ∧ near F 4) :
    Funded F := Supply.spend (purchase4 p m)

theorem mid (p : Valid F) (f : Funded F) :
    let d := toll F 3 + delta F 4
    let l := L Kind.step (W F 2)
    let h := L Kind.step (W F 7)
    2+l ≤ d ∧ (h = 0 → 3+l ≤ d) ∧
      (d ≤ 2+l ∨ (h = 0 ∧ d ≤ 3+l) → Zones.feeds (W F 2)) := by
  obtain ⟨H,l,a,k⟩ := f
  obtain ⟨w,t⟩ := run3 p
  have s := Supply.appendRun w a
  have y : Supply.ready (store3 F) (H ++ circuit3 F) := by
    rw [Supply.ready,List.map_append,List.append_assoc]
    exact ⟨fun _ h => List.mem_append.mpr (.inr (t h)),k⟩
  have h := len3 p
  have t1 := Supply.rank15 s y (basic3 p) 0 0
  have t2 : 15 ≤ H.length + (circuit3 F).length :=
    Nat.le_trans t1 (by rw [←List.length_append];exact List.length_filter_le _ _)
  refine ⟨by omega,?_,?_⟩
  · intro c
    have q := Supply.oneSide s y (basic3 p) (few p c)
    rw [List.length_append] at q
    omega
  intro m
  apply Supply.need s y (basic3 p)
  · intro x q
    have v := booked 2 (included3 p q)
    rw [Back.bookUnit] at v;exact v
  rw [List.length_append]
  rcases m with b|⟨b,d⟩
  · exact .inl (by omega)
  exact .inr ⟨by omega,few p b⟩

theorem cheapHigh (p : Valid F) (a : toll F 0 = 0) (b : Joint.margin F 7 = 0) :
    L Kind.step (W F 7) = 0 := by
  have v : near F 7 := preceding p (i:=0) (by decide) (by decide) (by decide)
    (by decide) a b (.inl (by decide))
  exact (show ∀ x ∈ Back.nearSet, L Kind.step x = 0 by native_decide) _ v

/-- If the computation for group 3 can supply three independent diagonal
signals within the excess at group 4, the entire routed count reaches 88. -/
theorem funded88 (p : Valid F) (f : Funded F) : 88 ≤ routedCost F := by
  apply Nat.le_of_not_gt;intro small
  have r := splitBound p
  change 83 + leftSide F + rightSide F ≤ routedCost F at r
  have pos := sidePositive p
  obtain ⟨d,h,feed⟩ := mid p f
  have e1 : toll F 1 = Joint.margin F 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F 4 + delta F 4 := rfl
  have e7 : toll F 7 = Joint.margin F 7 + delta F 7 := rfl
  unfold leftSide rightSide at r pos
  have n2 (c : toll F 2 = 0) (q : L Kind.step (W F 2) = 0) (m : Zones.feeds (W F 2)) :
      near F 2 := Zones.feedStep _ (ordinary p (i:=2) (by decide) (by decide) (by decide) c) q m
  have first (a : toll F 0 + toll F 1 + toll F 2 ≤ 1) : False := by
    have l : delta F 1 = 1 := by
      by_cases v : delta F 1 = 0
      · have := leftBill p (by omega) (.inl v);omega
      omega
    have v : L Kind.step (W F 2) = 0 ∧ Zones.feeds (W F 2) := by
      by_cases b : Joint.margin F 7 = 0
      · have y := cheapHigh p (by omega) b
        have c := h y
        exact ⟨by omega,feed (.inr ⟨y,by omega⟩)⟩
      exact ⟨by omega,feed (.inl (by omega))⟩
    have q := down1 p (by omega) (by omega) (n2 (by omega) v.1 v.2)
    have := leftBill p (by omega) (.inr q)
    omega
  have lb := Nat.lt_of_not_ge first
  have y : L Kind.step (W F 7) ≠ 0 := fun a => by have := h a;omega
  have z : toll F 0 ≠ 0 := fun a => y (cheapHigh p a (by omega))
  have q : delta F 1 = 0 ∨ near F 1 := by
    by_cases m : delta F 1 = 0
    · exact .inl m
    exact .inr (down1 p (by omega) (by omega) (n2 (by omega) (by omega) (feed (.inl (by omega)))))
  have := leftBill p (by omega) q
  omega

theorem tightFailure (p : Valid F) (c : routedCost F = 87) :
    ¬ Funded F ∧ (delta F 4 = 1 ∧ ¬near F 4 ∨ delta F 4 = 2) := by
  have k : ¬ Funded F := fun t => by have := funded88 p t;omega
  have n : ¬ (delta F 4 = 0 ∨ delta F 4 = 1 ∧ near F 4) := fun v => k (automatic p v)
  have z := tight p c
  have e4 : toll F 4 = Joint.margin F 4 + delta F 4 := rfl
  have e1 : toll F 1 = Joint.margin F 1 + delta F 1 := rfl
  unfold Split rightSide leftSide at z
  refine ⟨k,?_⟩
  by_cases a : delta F 4 = 1
  · exact .inl ⟨a,fun y => n (.inr ⟨a,y⟩)⟩
  right
  have u : delta F 4 ≠ 0 := fun y => n (.inl y)
  by_cases i : delta F 4 ≤ 2
  · omega
  have q : delta F 1 = 0 ∨ near F 1 := by
    by_cases y : delta F 1 = 0
    · exact .inl y
    exact .inr (down1 p (by omega) (by omega) (atThree p (by omega) (by omega)))
  have := leftBill p (by omega) q
  omega

theorem paid88 (p : Valid F) (f : Funded F) (a : repeats F ≤ absent F) :
    88 ≤ F.length := by
  have := balance F
  have := funded88 p f
  omega
#print axioms funded88
#print axioms tightFailure
end
end MC.Cut.Strip.Routes
