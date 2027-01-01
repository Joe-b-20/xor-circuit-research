import Lower74
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4000000

/-- Two inequalities for a single reversal. The selector may be chosen afterwards. -/
theorem stepBound {t : Bool} {gs : List Gate} {u : Int}
    (ok : Run t gs) (m : Least gs.length) (p : Bill gs (billKey t) u) :
    ∃ ds v, Run (!t) ds ∧ Bill ds (billKey (!t)) v ∧ ds.length = gs.length ∧
      128 + score t gs + 3*X gs - 3*(gs.length : Int) ≤ 2*Y ds - 2*Y gs ∧
      ∀ f, 6*(96 + score t gs + pressure t f gs - (gs.length : Int) - X gs) ≤
        (v - 4*Y ds) - (u - 4*Y gs) := by
  obtain ⟨ds,v,a,b,c,_,_,h,j⟩ := iterate ok m p
  have i := hits ok
  have l := load_eq t gs
  have A : invoice t gs = 26*((gs.filter (hit t)).length : Int) + 8*score t gs := by
    rw [account]
    unfold score extra N HH;omega
  refine ⟨ds,v,a,b,c,by omega,?_⟩
  intro f
  have := j f
  omega

theorem Y_range (gs : List Gate) : 0 ≤ Y gs ∧ Y gs ≤ (gs.length : Int) := by
  induction gs with
  | nil => simp [Y]
  | cons g gs ih =>
    rw [show Y (g::gs) = ee g + Y gs by simp [Y],List.length_cons]
    unfold ee; split <;> omega

/-- A nonnegative linear combination, shifted by a constant at fixed G. -/
def meter (a b : Nat) (gs : List Gate) (v : Int) : Int :=
  (a : Int)*(v + 4*((gs.length : Int) - Y gs)) + (b : Int)*(2*Y gs)

theorem metered {a b : Nat} {L : List Gate} {v : Int}
    (h : Bill L (billKey false) v) :
    0 ≤ meter a b L v ∧ meter a b L v ≤ ((a*(16*L.length) + b*(2*L.length) : Nat) : Int) := by
  have := Y_range L
  have := h.range
  have h1 : (0 : Int) ≤ a := by omega
  have h2 : (0 : Int) ≤ b := by omega
  unfold meter
  simp only [Int.natCast_add,Int.natCast_mul]
  exact ⟨Int.add_nonneg (Int.mul_nonneg h1 (by omega)) (Int.mul_nonneg h2 (by omega)),
    Int.add_le_add (Int.mul_le_mul_of_nonneg_left (by omega) h1)
      (Int.mul_le_mul_of_nonneg_left (by omega) h2)⟩

theorem weighted {gs : List Gate} (hc : Computes gs) (a b : Nat) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ T.length = F.length ∧
      F.length ≤ gs.length ∧ ∀ f g,
        (a : Int)*(6*(192 + tally F T + pressure false f F + pressure true g T -
             2*(F.length : Int) - (X F + X T))) +
        (b : Int)*(256 + tally F T + 3*(X F + X T) - 6*(F.length : Int)) ≤ 0 := by
  obtain ⟨L,_,w,_,l,_,e,_⟩ := paired (asRun hc)
  obtain ⟨_,u,_,_,key,_⟩ := transpose w (freshLeast w l)
  apply Classical.byContradiction
  intro fail
  have grow (n : Nat) : ∃ F v, Run false F ∧ Bill F (billKey false) v ∧
      F.length = L.length ∧ (n : Int) ≤ meter a b F v := by
    induction n with
    | zero => exact ⟨L,u,w,key,rfl,(metered key).1⟩
    | succ n ih =>
      obtain ⟨F,v,A,B,E,N⟩ := ih
      have k : Least F.length := E.symm ▸ l
      obtain ⟨T,w,C,D,Q,y1,j⟩ := stepBound A k B
      have k' : Least T.length := Q.symm ▸ k
      obtain ⟨R,r,H,U,Z,y2,i⟩ := stepBound C k' D
      have less : meter a b F v < meter a b R r := by
        apply Int.lt_of_not_ge
        intro no
        refine fail ⟨F,T,A,C,k,Q,by omega,?_⟩
        intro f g
        have p := j f
        have q : 6*(96 + score true T + pressure true g T - (T.length : Int) - X T) ≤
            (r - 4*Y R) - (w - 4*Y T) := i g
        change 128 + score true T + 3*X T - 3*(T.length : Int) ≤ _ at y2
        unfold tally
        have h₁ : (0 : Int) ≤ a := by omega
        have h₂ : (0 : Int) ≤ b := by omega
        apply Int.le_trans (b := (a : Int)*((r + 4*((R.length : Int) - Y R)) -
            (v + 4*((F.length : Int) - Y F))) + (b : Int)*(2*Y R - 2*Y F))
        · exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (by omega) h₁)
            (Int.mul_le_mul_of_nonneg_left (by omega) h₂)
        rw [Int.mul_sub (a : Int),Int.mul_sub (b : Int)]
        unfold meter at no
        omega
      exact ⟨R,r,H,U,Z.trans (Q.trans E),by omega⟩
  obtain ⟨_,_,_,bill,Z,K⟩ := grow (a*(16*L.length) + b*(2*L.length) + 1)
  have endBound := (metered (a:=a) (b:=b) bill).2
  rw [Z] at endBound
  omega
end MC.Reverse
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4000000

def over (t : Bool) (gs : List Gate) : Test := fun x =>
  let uses := rows t ++ gs.flatMap fun g => [g.1,g.2]
  decide (2 < uses.count x)

def P (t : Bool) (gs : List Gate) := pressure t (over t gs) gs

def cost (F T : List Gate) : Int :=
  192 + tally F T + P false F + P true T - (X F + X T)

theorem pressureBound {gs : List Gate} (hc : Computes gs) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ T.length = F.length ∧
      F.length ≤ gs.length ∧ cost F T ≤ 2*(F.length : Int) := by
  obtain ⟨F,T,f,t,m,l,e,p⟩ := weighted hc 1 0
  refine ⟨F,T,f,t,m,l,e,?_⟩
  have u := p (over false F) (over true T)
  unfold cost P
  omega

theorem pressure87 {gs : List Gate} (hc : Computes gs) (size : gs.length ≤ 87) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ T.length = F.length ∧
      F.length ≤ gs.length ∧ 18 + tally F T + P false F + P true T ≤ X F + X T := by
  obtain ⟨F,T,f,t,m,l,e,p⟩ := pressureBound hc
  unfold cost at p
  exact ⟨F,T,f,t,m,l,e,by omega⟩

theorem joint87 {gs : List Gate} (hc : Computes gs) (size : gs.length ≤ 87) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ T.length = F.length ∧
      F.length ≤ gs.length ∧ 4*tally F T + 3*(P false F + P true T) ≤ 212 := by
  obtain ⟨F,T,f,t,m,l,e,p⟩ := weighted hc 3 6
  refine ⟨F,T,f,t,m,l,e,?_⟩
  have u := p (over false F) (over true T)
  unfold P
  omega

#print axioms MC.Reverse.weighted
#print axioms MC.Reverse.pressure87
#print axioms MC.Reverse.joint87
end MC.Reverse
