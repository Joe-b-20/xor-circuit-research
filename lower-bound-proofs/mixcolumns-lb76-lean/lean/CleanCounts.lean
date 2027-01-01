import Focused35
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
noncomputable section

/-- The charged and incoming gates partition the visible gates. -/
theorem visiblePartition (F : List Gate) :
    visible F = (F.filter incoming).length + (F.filter charged).length := by
  unfold visible
  induction F with
  | nil => rfl
  | cons g F ih =>
    have t : incoming g → ¬ Triple.quiet (val g) := by simp [Seventh.incoming];grind
    simp only [List.filter_cons]
    have c : charged g = (!Triple.quiet (val g) && !incoming g) := rfl
    grind only [List.length_cons]

/-- The two extension counts keep or erase the reset edges, respectively. -/
def allSum (F : List Gate) := effective F + subtotal F + indicator F
def resetSum (F : List Gate) := resets F + full F + (F.filter extEntry).length

theorem cleanLimits (p : Valid F) (cl : Clean F [5,6,7]) :
    62 + allSum F ≤ F.length ∧ 62 + resetSum F ≤ F.length ∧
    visible F + 26 + (F.filter aux2).length + indicator F ≤ F.length ∧
    (F.filter aux2).length + indicator F ≤ full F := by
  have b := allBudget p cl
  have u := resetBudget p cl
  unfold allSum resetSum effective subtotal indicator resets
  exact ⟨by omega,by omega,visibleAux p cl,auxBound p cl⟩

theorem limitsEven (p : Valid F) (cl : Clean F [5,6,7])
    (t : F.length ≤ 62 + allSum F ∨ F.length ≤ 62 + resetSum F) :
    over F + 33 ≤ (F.filter charged).length ∧ 7 ≤ (F.filter Seventh.highOnly).length ∧
    evenActive F := by
  rcases t with u|u
  · unfold allSum effective subtotal indicator at u
    apply allParity p cl
    omega
  unfold resetSum resets at u
  apply resetParity p cl
  omega

theorem effectiveOrFifteen (p : Valid F) (n : effective F = 0) :
    15 ≤ subtotal F ∧ 18 ≤ (F.filter incoming).length + (F.filter aux2).length := by
  have m : 18 ≤ (F.filter incoming).length + (F.filter aux2).length :=
    Nat.le_of_not_gt fun t => by have := (crossing p.ok (by omega)).2;omega
  refine ⟨?_,m⟩
  by_cases y : 2 ≤ (exits2 F).length
  · exact (jointBoth p (stableZero n) y).1
  have := fourAux p
  have := allExtCount F
  unfold subtotal
  by_cases v : 0 < (exits2 F).length
  · have := twelve124 p v;omega
  have := eleven124 p.ok
  omega

/-- Zero effective repeats at length at most 77 force equality in all three
    counts. This conclusion allows quiet auxiliaries of arbitrary origin. -/
structure ZeroRepeat77 (F : List Gate) : Prop where
  len : F.length = 77
  paid4 : Joint.paid F 4 = 0
  overZero : over F = 0
  outside : subtotal F = 15
  incomingTotal : (F.filter incoming).length + (F.filter aux2).length = 18
  total : visible F + (F.filter aux2).length = 51
  charge : (F.filter charged).length = 33
  high : (F.filter Seventh.highOnly).length = 7
  live : (F.filter Triple.live).length = 26
  helpers : (F.filter Triple.helper).length = 10
  even : evenActive F

theorem zeroRepeat77 (p : Valid F) (l : F.length ≤ 77) (cl : Clean F [5,6,7])
    (n : effective F = 0) : ZeroRepeat77 F := by
  obtain ⟨u,v⟩ := effectiveOrFifteen p n
  obtain ⟨a,_,b,_⟩ := cleanLimits p cl
  have sum : allSum F = effective F + subtotal F + indicator F := rfl
  obtain ⟨c,h,e⟩ := limitsEven p cl (.inl (by omega))
  have := visiblePartition F
  have := split_charge F
  have := TwoGap.joint26 p
  have := TwoGap.jointTen p
  have := Triple.sixteen p
  have := Triple.extraCost F
  have pay : Joint.paid F 4 = 0 := by
    have z : indicator F = 0 := by omega
    simpa [indicator] using z
  exact ⟨by omega,pay,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,e⟩

/-- At a visible-plus-auxiliary count of 49 the 16 case is impossible.
    Every one of the 32 projected gates is then needed. -/
theorem joint49Floor (p : Valid F) (l : visible F + (F.filter aux2).length ≤ 49) :
    visible F + (F.filter aux2).length = 49 ∧ ¬ evenActive F ∧
    over F + (F.filter incoming).length + (F.filter aux2).length = 17 ∧
    (F.filter charged).length = over F + 32 := by
  have j := joint49 p.ok
  have c := visiblePartition F
  have n := overCost32 p.ok
  have odd : ¬ evenActive F := fun e => by have := even50 p e;omega
  have gt : 17 ≤ over F + (F.filter incoming).length + (F.filter aux2).length := by
    apply Nat.le_of_not_gt
    intro h
    have := (focused35 p (by omega)).1
    have := (exactJoint p.ok (by omega)).1
    omega
  exact ⟨by omega,odd,by omega,by omega⟩

structure Clean77Counts (F : List Gate) : Prop where
  low : 49 ≤ visible F + (F.filter aux2).length
  upper : visible F + (F.filter aux2).length + indicator F ≤ 51
  overCost : over F + (F.filter incoming).length + (F.filter aux2).length + indicator F ≤ 19
  budget : allSum F ≤ 15 ∧ resetSum F ≤ 15
  saturated : allSum F = 15 ∨ resetSum F = 15 →
    evenActive F ∧ 50 ≤ visible F + (F.filter aux2).length ∧
    over F + (F.filter incoming).length + (F.filter aux2).length + indicator F ≤ 18
  lowCase : visible F + (F.filter aux2).length = 49 →
    ¬ evenActive F ∧ 11 ≤ (F.filter Triple.helper).length ∧
    1 ≤ effective F ∧ allSum F ≤ 14 ∧ resetSum F ≤ 14
  focused : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16 →
    (F.filter incoming).length = 15 ∧ over F = 1 ∧ effective F = 1 ∧
    (F.filter aux2).length = 0 ∧ 35 ≤ (F.filter charged).length ∧
    ((F.filter charged).length = 35 ∧ ¬ evenActive F ∨
      (F.filter charged).length = 36 ∧ Joint.paid F 4 = 0 ∧ F.length = 77)
  noRepeat : effective F = 0 → ZeroRepeat77 F
  noExit : (exits2 F).length = 0 →
    ZeroRepeat77 F ∧ effective F = 0 ∧ resets F = 0 ∧
    (F.filter incoming).length = 14 ∧ (F.filter aux2).length = 4 ∧
    (F.filter extEntry).length = 11 ∧ (F.filter allExt).length = 11 ∧ full F = 4
  repeated : 1 ≤ effective F → 0 < (exits2 F).length ∧
    15 ≤ (F.filter incoming).length ∧ 12 ≤ (F.filter extEntry).length ∧
    (F.filter aux2).length + indicator F ≤ full F ∧ full F ≤ 2

theorem clean77 (p : Valid F) (l : F.length ≤ 77) (cl : Clean F [5,6,7]) :
    Clean77Counts F := by
  obtain ⟨a,b,c,d⟩ := cleanLimits p cl
  have r := overVisible32 p.ok
  have w := visiblePartition F
  have v := joint49 p.ok
  have sat (t : allSum F = 15 ∨ resetSum F = 15) :=
    limitsEven p cl (by omega)
  have s : allSum F = effective F + (F.filter allExt).length +
      (F.filter aux2).length + indicator F := by unfold allSum subtotal;omega
  have q : resetSum F = resets F + full F + (F.filter extEntry).length := rfl
  have m := (compareRepeats F).2.1
  have x := allExtCount F
  have g := eleven124 p.ok
  have f := fourAux p
  have z := fourteen p.ok
  refine ⟨v,by omega,by omega,⟨by omega,by omega⟩,?_,?_,?_,zeroRepeat77 p l cl,?_,?_⟩
  · intro t
    obtain ⟨j,_,h⟩ := sat t
    exact ⟨h,even50 p h,by omega⟩
  · intro eq
    have bad : ¬ evenActive F := fun e => by have := even50 p e;omega
    have ne : ¬(allSum F = 15 ∨ resetSum F = 15) := fun t => bad (sat t).2.2
    have lo : 11 ≤ (F.filter Triple.helper).length := by
      apply Nat.le_of_not_gt
      intro n
      exact bad (fun _ m t => TwoGap.Shear.even p.ok (by omega) m t)
    have real : 1 ≤ effective F := by
      apply Nat.le_of_not_gt
      intro u
      exact bad (zeroRepeat77 p l cl (by omega)).even
    exact ⟨bad,lo,real,by omega,by omega⟩
  · intro h
    obtain ⟨i,e,o,t,_⟩ := exactJoint p.ok h
    obtain ⟨j,k⟩ := focused35 p h
    refine ⟨i,o,e,t,j,?_⟩
    by_cases lt : (F.filter charged).length ≤ 35
    · exact .inl ⟨by omega,fun u => by have := k u;omega⟩
    have pay : Joint.paid F 4 = 0 := by
      have : indicator F = 0 := by omega
      simpa [indicator] using this
    exact .inr ⟨by omega,pay,by omega⟩
  · intro no
    have n : effective F = 0 := by omega
    have cost := zeroRepeat77 p l cl n
    have h := cost.incomingTotal
    exact ⟨cost,n,by omega,by omega,by omega,by omega,by omega,by omega⟩
  intro pos
  have ex : 0 < (exits2 F).length := by omega
  obtain ⟨g,k⟩ := List.exists_mem_of_length_pos ex
  have t := twelve124 p ex
  exact ⟨ex,fifteen p.ok (columnTwoRank p k List.mem_cons_self),t,d,by omega⟩

#print axioms clean77

/-- When the fourth plane is paid, the cleaner count has no room at 76.
    The last unit of slack would force an even projection, whose visible
    cost is already too high. -/
theorem paidFour77 (p : Valid F) (cl : Clean F [5,6,7]) :
    76 + indicator F ≤ F.length := by
  have u := MC.unrestricted76 p.ok
  by_cases z : Joint.paid F 4 = 0
  · simpa [indicator,z] using u
  have d : indicator F = 1 := by simp [indicator,z]
  apply Nat.le_of_not_gt
  intro k
  have l : F.length ≤ 76 := by omega
  have t := real76 p l cl
  obtain ⟨a,b,c,_⟩ := cleanLimits p cl
  have g := t.real
  have h := t.minimum
  have eq : allSum F = effective F + (F.filter allExt).length +
      (F.filter aux2).length + indicator F := by unfold allSum subtotal;omega
  have e := (limitsEven p cl (.inl (by omega))).2.2
  have := even50 p e
  omega

structure Clean76Counts (F : List Gate) : Prop extends RealBoundary F where
  paid4 : Joint.paid F 4 = 0
  band : 49 ≤ visible F + (F.filter aux2).length ∧ visible F + (F.filter aux2).length ≤ 50
  budget : 13 ≤ allSum F ∧ allSum F ≤ 14 ∧ 13 ≤ resetSum F ∧ resetSum F ≤ 14
  charge : 33 ≤ (F.filter charged).length ∧ (F.filter charged).length ≤ 35
  incomingBand : 15 ≤ (F.filter incoming).length ∧
    (F.filter incoming).length + (F.filter aux2).length ≤ 17
  repeated : 1 ≤ over F ∧ over F ≤ 3 ∧
    over F + (F.filter incoming).length + (F.filter aux2).length ≤ 18
  saturated : allSum F = 14 ∨ resetSum F = 14 →
    evenActive F ∧ 7 ≤ (F.filter Seventh.highOnly).length ∧
    visible F + (F.filter aux2).length = 50 ∧
    over F + (F.filter incoming).length + (F.filter aux2).length ≤ 17
  slack : ¬ evenActive F → effective F = 1 ∧ resets F = 1 ∧ full F = 0 ∧
    (F.filter allExt).length = 12 ∧ (F.filter extEntry).length = 12 ∧
    (F.filter aux2).length = 0 ∧ 11 ≤ (F.filter Triple.helper).length
  lowCase : visible F + (F.filter aux2).length = 49 →
    ¬ evenActive F ∧ over F ≤ 2 ∧ (F.filter incoming).length ≤ 16 ∧
    (F.filter charged).length ≤ 34
  focused : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16 →
    (F.filter incoming).length = 15 ∧ over F = 1 ∧ (F.filter aux2).length = 0 ∧
    (F.filter charged).length = 35 ∧ visible F = 50 ∧ ¬ evenActive F ∧
    effective F = 1 ∧ resets F = 1 ∧ full F = 0 ∧ (F.filter extEntry).length = 12
  even : evenActive F →
    over F + (F.filter incoming).length + (F.filter aux2).length = 17 ∧
    (F.filter charged).length = over F + 33 ∧ visible F + (F.filter aux2).length = 50
  oneAux : (F.filter aux2).length = 1 → evenActive F ∧ (F.filter incoming).length = 15 ∧
    over F = 1 ∧ (F.filter charged).length = 34 ∧ visible F = 49
  most : over F + (F.filter incoming).length + (F.filter aux2).length = 18 →
    ¬ evenActive F ∧ (F.filter charged).length = over F + 32 ∧ visible F = 50

theorem clean76 (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    Clean76Counts F := by
  have t := real76 p l cl
  have m := clean77 p (by omega) cl
  have pay := paidFour77 p cl
  have z : Joint.paid F 4 = 0 := by
    have : indicator F = 0 := by omega
    simpa [indicator] using this
  obtain ⟨a,b,c,d⟩ := cleanLimits p cl
  have v := visiblePartition F
  have n := overCost32 p.ok
  have r := t.real
  have lo := m.low
  obtain ⟨_,i,j,_⟩ := m.repeated r
  obtain ⟨u,w,_⟩ := compareRepeats F
  have y := allExtCount F
  have s : allSum F = effective F + (F.filter allExt).length +
      (F.filter aux2).length + indicator F := by unfold allSum subtotal;omega
  have q : resetSum F = resets F + full F + (F.filter extEntry).length := rfl
  have sat (h : allSum F = 14 ∨ resetSum F = 14) :=
    limitsEven p cl (by omega)
  have odd (k : ¬ evenActive F) : allSum F < 14 ∧ resetSum F < 14 := by
    have ne : ¬(allSum F = 14 ∨ resetSum F = 14) := fun h => k (sat h).2.2
    omega
  have eqEven (e : evenActive F) :
      over F + (F.filter incoming).length + (F.filter aux2).length = 17 ∧
      (F.filter charged).length = over F + 33 ∧ visible F + (F.filter aux2).length = 50 := by
    have := overEven p e
    have lo : 17 ≤ over F + (F.filter incoming).length + (F.filter aux2).length := by
      apply Nat.le_of_not_gt
      intro k
      have := (focused35 p (by omega)).2 e
      omega
    omega
  refine ⟨t,z,⟨lo,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,
    ⟨by omega,by omega⟩,⟨i,by omega⟩,⟨by omega,by omega,by omega⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨j,g,e⟩ := sat h
    have := even50 p e
    exact ⟨e,g,by omega,by omega⟩
  · intro k
    obtain ⟨f,g⟩ := odd k
    have help : 11 ≤ (F.filter Triple.helper).length := by
      apply Nat.le_of_not_gt
      intro h
      exact k (fun _ m t => TwoGap.Shear.even p.ok (by omega) m t)
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,help⟩
  · intro h
    exact ⟨(m.lowCase h).1,by omega,by omega,by omega⟩
  · intro h
    obtain ⟨i,u,k,b,v,t⟩ := m.focused h
    have neg : ¬ evenActive F := fun e => by have := eqEven e;omega
    have := odd neg
    exact ⟨i,u,b,by omega,by omega,neg,k,by omega,by omega,by omega⟩
  · exact eqEven
  · intro g
    have e := (sat (.inl (by omega))).2.2
    have := eqEven e
    exact ⟨e,by omega,by omega,by omega,by omega⟩
  intro h
  have k : ¬ evenActive F := fun e => by have := overEven p e;omega
  have := odd k
  exact ⟨k,by omega,by omega⟩

#print axioms paidFour77
#print axioms clean76
end
end MC.Cut.Strip.Fold.Triad.Exterior
