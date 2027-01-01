import Matched75
namespace MC.Matching
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

variable {F T gs : List Gate} {e a : Int}

/-- Both inequalities in the reversal payment are equalities at the
actual overloaded signals. This calculation has no gate-count assumption. -/
theorem exactPay (h : Stable F T e a) :
    96 + score false F + overflowAt false F - (F.length : Int) + X F - 2*X T = a-e ∧
    96 + score true T + overflowAt true T - (F.length : Int) + X T - 2*X F = e-a := by
  have p := h.fPay (busy F (core false)).contains
  have q := h.tPay (busy T (core true)).contains
  rw [(pressureReading h.forward (freshLeast h.forward h.minimum)).1] at p
  rw [(pressureReading h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum))).1] at q
  have := pressureEquality h
  omega

theorem tagAtGate {u : Reverse.Vector} {U : Word} (c : Record gs u U)
    {g : Gate} (m : g ∈ gs) :
    ∃ r ∈ U, ∀ x ∈ eqn g, degreeAt gs x = 1 → u x = r := by
  induction c with
  | nil => contradiction
  | @step G f L k r z ih =>
    have off (x : Mask) : (eqn k).count x = 0 → bump k r x = 0#32 := by
      simp [eqn,List.count_cons,bump,unitV,addV]
      split <;> split <;> split <;> simp_all
    have hit (x : Mask) : (eqn k).count x = 1 → bump k r x = r := by
      simp [eqn,List.count_cons,bump,unitV,addV]
      split <;> split <;> split <;> simp_all
    have cnt (x) : degreeAt (k::G) x = (eqn k).count x + degreeAt G x := by simp [degreeAt]
    rcases List.mem_cons.mp m with m|m
    · subst k
      refine ⟨r,List.mem_cons_self,?_⟩
      intro x i d
      have j := List.count_pos_iff.mpr i
      rw [cnt] at d
      rw [addV,hit x (by omega),(readOne z x).1 (by omega),BitVec.xor_zero]
    obtain ⟨w,i,j⟩ := ih m
    refine ⟨w,List.mem_cons_of_mem _ i,?_⟩
    intro x b d
    have pos : 0 < degreeAt G x := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨g,m,b⟩)
    rw [cnt] at d
    rw [addV,off x (by omega),BitVec.zero_xor,j x b (by omega)]

def Separated (t : Bool) (gs : List Gate) :=
  ∀ g ∈ gs, ∀ x ∈ singles t gs, ∀ y ∈ singles t gs,
    x ∈ eqn g → y ∈ eqn g → x = y

theorem injective (t : Bool) :
    ∀ x ∈ core t, ∀ y ∈ core t, originKey t x = originKey t y → x = y := by
  have q : (core t).all fun x => (core t).all fun y =>
      (originKey t x != originKey t y || x == y) := by cases t <;> native_decide
  intro x i y j k
  have b := List.all_eq_true.mp (List.all_eq_true.mp q _ i) _ j
  simpa [k] using b

theorem separated {t : Bool} {U : Word} (c : Record gs (originKey t) U) : Separated t gs := by
  intro g m x i y j u v
  obtain ⟨_,_,p⟩ := tagAtGate c m
  obtain ⟨a,b⟩ := List.mem_filter.mp i
  obtain ⟨l,k⟩ := List.mem_filter.mp j
  exact injective t x a y l ((p x u (beq_iff_eq.mp b)).trans (p y v (beq_iff_eq.mp k)).symm)

/-- A necessary condition for any improvement to 88, with the 75-only
classification guarded explicitly. The two circuits can be chosen together. -/
theorem below88 (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Stable F T e a ∧ 75 ≤ F.length ∧ F.length ≤ gs.length ∧ F.length ≤ 87 ∧
      (∀ p ∈ boundaryPairs,
        (degreeAt F p.1 = 1 ∧ 2 ≤ degreeAt T p.2) ∨
        (degreeAt T p.2 = 1 ∧ 2 ≤ degreeAt F p.1)) ∧
      (singles false F).length + (singles true T).length = 64 ∧
      Separated false F ∧ Separated true T ∧
      96 + score false F + overflowAt false F - (F.length : Int) + X F - 2*X T = a-e ∧
      96 + score true T + overflowAt true T - (F.length : Int) + X T - 2*X F = e-a ∧
      (F.length = 75 → Matched F T ∧ shape F T ∈ PrivateHelper.reduced) := by
  obtain ⟨F,T,e,a,h,k⟩ := simultaneous hc
  obtain ⟨U,V,f,_⟩ := h.history
  have b := f.back
  rw [switchKey] at b
  have ok : Computes F := ⟨h.forward.1,fun _ m => h.forward.2 (List.mem_append.mpr (.inr m))⟩
  exact ⟨F,T,e,a,h,unrestricted75 ok,k,Nat.le_trans k n,fun _ i => exactOne h i,
    (counts h).1,separated (t:=false) f.front,separated (t:=true) b,(exactPay h).1,(exactPay h).2,
    fun e => ⟨classification h e,PrivateHelper.necessary h e⟩⟩

#print axioms MC.Matching.exactPay
#print axioms MC.Matching.below88
end MC.Matching
