import SupplyTight
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {F : List Gate} {i : Nat}
noncomputable section
open Classical
open Kind Back Back.Edge
open Zones (finiteStep)

theorem freeStep (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i) (f : ¬freePos i)
    (s : prev i ∈ positions) (b : ¬freePos (prev i))
    (n : toll F i = 0) (d : Joint.margin F (prev i) = 0)
    (v : L Kind.step (W F i) = 0) : near F (prev i) := by
  have e := exactMargin p s d
  rw [Joint.fee,if_neg b] at e
  have t : size F i + 4 + L Kind.diag (W F i) + L Kind.step (W F (prev i)) ≤
      14 + feeExtra i := by
    rw [toll,delta,feeAt,if_neg a,if_neg b,billAt,if_neg a] at n
    unfold needed at n;unfold feeExtra W;omega
  obtain ⟨r,⟨k⟩⟩ := fullRun p m a
  change Data (W F i) (W F (prev i)) (W F 7) _ _ _ at k
  apply finiteStep
  · split at e
    · exact .inl e
    exact .inr e
  have c := k.cf;have y := k.size
  have hc := ordinary p m a f n
  have h1 := (lefts (W F i)).1;have h2 := (rights r).1
  have h3 := k.ae;have h4 := k.be
  right;omega

theorem cheapTail (p : Valid F) (t : tailCost F = 0) (v : L Kind.step (W F 7) = 0) :
    near F 4 := by
  unfold tailCost at t
  have a : near F 6 := freeStep p (i:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
    (by rw [show prev 7 = 6 by decide];unfold toll at t;omega) v
  have h : near F 5 := preceding p (i:=6) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by rw [show prev 6 = 5 by decide];unfold toll at t;omega) (.inr a)
  exact preceding p (i:=5) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by rw [show prev 5 = 4 by decide];omega) (.inr h)

theorem lowPrice (p : Valid F) (c : routedCost F = 87) (t : toll F 3 = 1) :
    0 < L Kind.step (W F 2) := by
  apply Nat.lt_of_not_ge;intro z
  obtain ⟨_,h⟩ := oneOrTwo p c
  have a : leftSide F = 1 ∨ leftSide F = 2 ∧ tailCost F = 0 ∧ ¬near F 4 ∧ 0 < toll F 0 := by
    rcases h with ⟨b,_⟩|b
    · rcases b.2.2 with ⟨_,v|v⟩|⟨s,_,d,v|v⟩
      · exact .inl v.1
      · omega
      · exact .inr ⟨v.1,s,b.2.1,d⟩
      omega
    exact .inl b.2.1
  have w : toll F 1 = Joint.margin F 1 + delta F 1 := rfl
  unfold leftSide at a
  have r : delta F 1 = 0 ∨ near F 1 := by
    by_cases d : delta F 1 = 0
    · exact .inl d
    exact .inr (freeStep p (i:=2) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by rw [show prev 2 = 1 by decide];omega) (by omega))
  have k := leftBill p (by omega) r
  rcases a with a|a
  · omega
  exact a.2.2.1 (cheapTail p a.2.1 (by omega))

theorem floor87 (p : Valid F) (c : routedCost F = 87) :
    (circuit3 F).length = 13 ∧ L Kind.step (W F 2) = toll F 3 ∧
      Supply.five (available3 F) ∧
      (¬Right.narrow (W F 2) ∨ ¬Right.narrow (W F 7)) := by
  obtain ⟨_,k⟩ := oneOrTwo p c
  have l : toll F 3 = 0 ∨ toll F 3 = 1 := by
    rcases k with ⟨_,e|e⟩|e <;> omega
  have y := getFive p (by rcases k with h|h
                          · exact .inl (Nat.le_of_eq h.1.1)
                          exact .inr ⟨h.1.1,h.1.2.1⟩)
  have n := basicBill p
  have r := len3 p
  have m : (circuit3 F).length = 13 ∧ L Kind.step (W F 2) = toll F 3 := by
    have := lowPrice p c;omega
  refine ⟨m.1,m.2,y,?_⟩
  have sm (i : Nat) (a : Right.narrow (W F i)) : Supply.small (store3 F) i := by
    apply Supply.limited a
    intro x h
    have v := booked i (included3 p h)
    rw [Back.bookUnit] at v;exact v
  by_cases u : Right.narrow (W F 2)
  · right;intro v
    obtain ⟨w,o⟩ := run3 p
    have := Supply.exclude w o (basic3 p) (sm _ v) (sm _ u) List.mem_cons_self y
    omega
  exact .inl u

theorem narrow88 (p : Valid F) (u : Right.narrow (W F 2)) (v : Right.narrow (W F 7)) :
    88 ≤ routedCost F := by
  have := route87 p
  apply Nat.le_of_not_gt;intro h
  exact ((floor87 p (by omega)).2.2.2.resolve_left (fun q => q u)) v
#print axioms floor87
#print axioms narrow88
end
end MC.Cut.Strip.Routes
