import BridgeCeiling
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Matching
noncomputable section
open Classical
set_option maxHeartbeats 4600000
variable {F T gs : List Gate} {e a : Int}

theorem top (p : Stable F T e a) (n : F.length = 76) (r : Rim.load true T = 97) :
    Top T := by
  have m := p.sameLength.trans n
  have fr := freshLeast p.dual (p.sameLength.symm ▸ p.minimum)
  have v := Matching.volume p.dual fr
  have u := Rim.ceiling p n
  have t := (Ten.reverseLimits p n).2.1
  unfold Rim.load at r
  exact ⟨p.dual,fr,p.backUse,m,by omega,by omega,by omega⟩

def At97 (T : List Gate) : Prop :=
  3 ≤ Y T + HH true T ∧ (far T).length ≤ 1 ∧
    ((far T).length = 1 → 2 ≤ (absent true T).length ∧ Y T + HH true T ≤ 7 ∧
      (4 ≤ (absent true T).length → Y T + HH true T ≤ 4))

theorem transpose97 (p : Stable F T e a) (n : F.length = 76) (r : Rim.load true T = 97) :
    At97 T := by
  have c := top p n r
  have k := lowerThree c (p.sameLength.symm ▸ p.minimum)
  refine ⟨k,?_,?_⟩
  · by_cases u : 1 ≤ (far T).length
    · exact Nat.le_of_eq (onlyOne c k u).1
    omega
  intro u
  have pos : 1 ≤ (far T).length := by omega
  exact ⟨(initialCap c k pos).2.1,(onlyOne c k pos).2⟩

/-- The rank and distance restrictions before using any gate count. -/
def AcrossSizes (T : List Gate) : Prop :=
  (b T ≤ 2 → 4 ≤ b T + ((shadow T).length:Int)) ∧
  (b T ≤ 2 → ∃ h i, Source T h i) ∧
  (b T + ((far T).length:Int) < 3 → ∃ x ∈ far T, Triple T x) ∧
  (HH true T = 0 → b T ≤ 1 → (far T).length ≤ 2 → Toll T) ∧
  (HH true T = 0 → b T ≤ 2 →
    2*((3-(far T).length)*(close T).length) ≤
      (Dense.holes true T (close T)).length + 2*((3-(far T).length)*(3-(far T).length)))

theorem general (ok : Run true T) (fr : Fresh T) (use : NoLeaf true T) : AcrossSizes T :=
  ⟨shadowBound ok,clash ok,tripleNeeded ok,
   fun h => twoLabels ok fr (ample ok fr use h),
   fun h => neighborhoodBill ok fr (ample ok fr use h)⟩

def Remaining76 (F T : List Gate) (e a : Int) : Prop :=
  Peak.Remaining F T e a ∧ AcrossSizes T ∧ (Rim.load true T = 97 → At97 T)

theorem frontier76 (hc : Computes gs) (n : gs.length ≤ 76) :
    ∃ F T e a, Remaining76 F T e a := by
  obtain ⟨F,T,e,a,k⟩ := Peak.frontier hc n
  have p := k.1
  exact ⟨F,T,e,a,k,general p.dual (freshLeast p.dual (p.sameLength.symm ▸ p.minimum)) p.backUse,
    transpose97 p k.2.1⟩

theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔ ¬ ∃ F T e a, Remaining76 F T e a := by
  constructor
  · rintro k ⟨F,T,e,a,p,_⟩
    exact Peak.criterion77.mp k ⟨F,T,e,a,p⟩
  intro no gs hc
  apply Nat.le_of_not_gt;intro s
  exact no (frontier76 hc (by omega))

def Candidate88 (F T : List Gate) (e a : Int) : Prop :=
  Peak.Candidate F T e a ∧ AcrossSizes T ∧ (F.length = 76 → Rim.load true T = 97 → At97 T)

theorem below88 (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Candidate88 F T e a ∧ F.length ≤ gs.length := by
  obtain ⟨F,T,e,a,k,u⟩ := Peak.below88 hc n
  have p := k.1
  exact ⟨F,T,e,a,⟨k,general p.dual (freshLeast p.dual (p.sameLength.symm ▸ p.minimum)) p.backUse,
    transpose97 p⟩,u⟩

/-- The nonexistence side remains open. -/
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
end
#print axioms MC.Bridge.transpose97
#print axioms MC.Bridge.criterion77
#print axioms MC.Bridge.criterion88
end MC.Bridge
