import DualMass
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {t : Bool} {F T : List Gate} {W U : Word} {d : Vector} {D : Test}

theorem nullTest (a : Additive D) : D 0 = false := by
  have h := a 0 0
  simpa using h

def support (W : Word) (D : Test) (d : Vector) := W.filter fun x => D (d x)

theorem codeAdd (a : Additive D) (W : Word) (d b : Vector) :
    xx (support W D (d ⊕ₘ b)) = xx (support W D d) ^^^ xx (support W D b) := by
  induction W with
  | nil => simp [xx,support]
  | cons x W ih =>
    simp only [support,List.filter_cons,addV,a _ _] at ih ⊢
    cases p : D (d x) <;> cases q : D (b x) <;> simp [xx] at ih ⊢ <;>
      rw [ih] <;> bv_decide

theorem codeUnit (a : Additive D) (n : W.Nodup) (x r : Mask) :
    support W D (unitV x r) = if x ∈ W ∧ D r then [x] else [] := by
  induction W with
  | nil => simp [support]
  | cons y W ih =>
    obtain ⟨m,u⟩ := List.nodup_cons.mp n
    specialize ih u
    unfold support at ih ⊢
    rw [List.filter_cons,ih]
    by_cases k : x = y
    · subst y;simp [unitV,m]
    simp [unitV,k,show D 0#32 = false from nullTest a]

theorem codeZero (rec : Record F d U) (a : Additive D) (n : W.Nodup)
    (sub : ∀ g ∈ F, eqn g ⊆ W) : xx (support W D d) = 0 := by
  induction rec with
  | nil => simp [support,Reverse.blank,show D 0#32 = false from nullTest a,xx]
           rw [List.filter_eq_nil_iff.mpr (by simp)];rfl
  | @step G b V g r s ih =>
    have h := sub g List.mem_cons_self
    rw [codeAdd a,ih (fun _ i => sub _ (List.mem_cons_of_mem _ i)),bump,
      codeAdd a,codeAdd a,codeUnit a n,codeUnit a n,codeUnit a n]
    have l := h (by simp [eqn] : val g ∈ eqn g)
    have i := h (by simp [eqn] : g.1 ∈ eqn g)
    have j := h (by simp [eqn] : g.2 ∈ eqn g)
    unfold val at l
    cases f : D r <;> simp [l,i,j,xx,val,BitVec.xor_assoc]
    bv_decide

def markEven (x : Mask) := !oddMask x

theorem markEq (g : Gate) : parity markEven (eqn g) = true := by
  simp only [markEven,parity,eqn,List.foldr_cons,List.foldr_nil,val,odd_additive _ _]
  cases oddMask g.1 <;> cases oddMask g.2 <;> rfl

theorem evenRec (rec : Record F d U) (a : Additive D) (n : W.Nodup)
    (sub : ∀ g ∈ F, eqn g ⊆ W) :
    D (pairing markEven W d) = decide ((U.filter D).length % 2 = 1) := by
  induction rec with
  | nil => rw [emptyPair,nullTest a];rfl
  | @step G b V g r s ih =>
    rw [linear,a,atGate _ n (sub _ List.mem_cons_self),markEq,if_pos rfl,
      ih (fun _ i => sub _ (List.mem_cons_of_mem _ i)),List.filter_cons]
    cases e : D r
    · simp
    simp only [if_true,List.length_cons,Bool.true_xor]
    apply Bool.eq_iff_iff.mpr
    simp;omega

theorem blankEven (W : Word) (t : Bool) : pairing markEven W (originKey t) = 0 := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    change (if markEven x then originKey t x else 0) ^^^ pairing markEven W (originKey t) = 0
    by_cases i : x ∈ core t
    · simp [markEven,boundary_odd _ _ i,ih]
    simp [away i,ih]

theorem evenMass (p : Duality t F T U) (a : Additive D) : mass (!t) T D % 2 = 0 := by
  have h := evenRec p.recd a (wiresND p.fr) (fun _ i => allWires p.ok.1 i)
  rw [blankEven,nullTest a] at h
  rw [p.bill]
  have n : ¬ (U.filter D).length % 2 = 1 := of_decide_eq_false h.symm
  omega
#print axioms MC.Dual.evenMass
end MC.Dual
