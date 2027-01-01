import DegreeCost
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 3400000
noncomputable section
variable {t : Bool} {gs F T : List Gate} {e a : Int}

/-- The two alternatives share the same restrictions on contact degrees.
The graph is counted in ordered pairs, one in each direction. -/
def Strict (t : Bool) (gs : List Gate) :=
  let H := helpers t gs
  let D : Int := (five t gs H).length
  let P : Int := (usedPairs t gs H).length
  let f := stat t gs isFull
  let s : Int := (loaded t gs).length
  let B : Int := if t then 8 else 6
  let M : Int := if t then 36 else 48
  (∀ h ∈ H, 3 ≤ degree t gs h ∧ degree t gs h ≤ 5) ∧ D ≤ 2 ∧
  f ≤ 7 ∧ s ≤ limitS t ∧ f+2*s ≤ limitF t ∧
  B ≤ f+s ∧ f+s ≤ B+2 ∧ P ≤ M ∧ M-4 ≤ P ∧
  2*D + (M-P) ≤ 2*(f+s-B)

def Branch (t : Bool) (gs : List Gate) :=
  X gs = 29 ∧ (absent t gs).length = (if t then 7 else 8) ∧ HH t gs = 0 ∧
  0 ≤ Y gs ∧ Y gs ≤ (if t then 1 else 2) ∧
  ((helpers t gs).length : Int) = 14 - Y gs

theorem strict (ok : Run t gs) (fr : Fresh gs) (use : NoLeaf t gs)
    (r : overflowAt t gs ≤ 1) (branch : Branch t gs) : Strict t gs := by
  obtain ⟨x,q,no,_,y,h⟩ := branch
  have v := budget ok.1 fr r
  change ((loaded t gs).length : Int) ≤ limitS t ∧ stat t gs isFull +
    2*((loaded t gs).length : Int) ≤ limitF t at v
  have i := (jointPrice ok fr).2
  have b := Five.packing ok.1 fr t
  have g := fullBudget ok.1 fr t
  have l := (labelCounts ok.1 fr t).1
  have m := minimumContacts ok fr
  have w := lossFormula t gs (helpers t gs)
  change penalty t gs (helpers t gs) = 10*((helpers t gs).length : Int) +
    2*stat t gs isFull + 2*stat t gs plain + Five.bill t gs (helpers t gs) -
    4*(allContacts t gs (helpers t gs)).length at w
  have p : Five.limit (absent t gs).length = if t then 36 else 48 := by
    rw [q];cases t <;> decide
  rw [p] at b
  have c : (absent t gs).length ∈ [7,8] := by rw [q];cases t <;> decide
  have bill :
      let P := Five.bill t gs (helpers t gs)
      let R := penalty t gs (helpers t gs)
      let f := stat t gs isFull
      let s : Int := (loaded t gs).length
      let M : Int := if t then 36 else 48
      let B : Int := if t then 8 else 6
      f ≤ 7 ∧ f+s ≤ B+2 ∧ R + (M-P) ≤ 2*(f+s-B) ∧ R ≤ 4 := by
    dsimp only
    cases t <;> simp only [limitS,limitF,needBits,if_true,if_false,Bool.false_eq_true] at * <;> omega
  dsimp only at bill
  obtain ⟨all,e,d⟩ := smallLoss ok fr use no c (H:=helpers t gs) (List.Subset.refl _) bill.2.2.2
  unfold Strict
  dsimp only
  refine ⟨all,?_,bill.1,v.1,v.2,?_,bill.2.1,?_,?_,?_⟩ <;> omega

def FiveCases (F T : List Gate) :=
  (ForwardCase F ∧ Strict false F) ∨ (TransposeCase T ∧ Strict true T)

theorem force (h : Stable F T e a) (n : F.length = 75) : FiveCases F T := by
  have z := (PrivateHelper.low h n).1
  have p := paid h n
  rcases cases75 h n with f|b
  · have save := f
    obtain ⟨x,q,no,v,y,k,_⟩ := f
    exact .inl ⟨save,strict h.forward (freshLeast h.forward h.minimum) h.frontUse
      (by omega) ⟨x,q,no,v,y,k⟩⟩
  have save := b
  obtain ⟨x,q,no,v,y,k,_⟩ := b
  exact .inr ⟨save,strict h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum)) h.backUse
    (by omega) ⟨x,q,no,v,y,k⟩⟩

/-- Any improvement to 88 yields a shortest pair. The implication restricts
the pair only when its size equals 75. -/
theorem reduction (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Stable F T e a ∧ 75 ≤ F.length ∧ F.length ≤ gs.length ∧
      (Matching.singles false F).length + (Matching.singles true T).length = 64 ∧
      Matching.Separated false F ∧ Matching.Separated true T ∧
      (F.length = 75 → shape F T ∈ remaining75 ∧ FiveCases F T ∧
        Matching.Matched F T ∧ Matching.possible (overflowAt false F) (shape F T) = true) := by
  obtain ⟨F,T,e,a,h,l,b,s,u,v,w⟩ := below88 hc n
  exact ⟨F,T,e,a,h,l,b,s,u,v,fun i => ⟨required h i,force h i,(w i).2⟩⟩

/-- The next lower bound is equivalent to excluding these specific pairs. -/
theorem criterion76 :
    (∀ G, Computes G → 76 ≤ G.length) ↔
    ¬ ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ remaining75 ∧
      FiveCases F T ∧ Matching.Matched F T ∧
      Matching.possible (overflowAt false F) (shape F T) = true := by
  constructor
  · rintro lower ⟨F,T,e,a,h,n,_⟩
    have c : Computes F := ⟨h.forward.1,fun _ m => h.forward.2 (List.mem_append.mpr (.inr m))⟩
    have := lower _ c;omega
  intro no G c
  apply Classical.byContradiction
  intro small
  obtain ⟨F,T,e,a,h,n,k,_,_,_,u⟩ := reduction c (by omega)
  have i : F.length = 75 := by omega
  exact no ⟨F,T,e,a,h,i,u i⟩
end
#print axioms MC.Lane.strict
#print axioms MC.Lane.reduction
#print axioms MC.Lane.criterion76
end MC.Lane
