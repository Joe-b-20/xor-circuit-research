import Core97
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge MC.Innovations
set_option maxHeartbeats 6300000
noncomputable section
open Classical
variable {gs : List Gate} {e a c : Mask} {g : Gate} {L : Word}

/-- An even label can be on either side of a gate equation. Count it modulo two. -/
def parityAt (e : Mask) (g : Gate) :=
  (g.1 == e) ^^ (g.2 == e) ^^ (val g == e)

def changeAt (e a x : Mask) := if x = e then a else shade x

theorem effect (e a : Mask) (g : Gate) :
    projectGate (changeAt e a) g =
      if parityAt e g then (chargeOf g ^^^ shade e) ^^^ a else chargeOf g := by
  have p : (eqn g).Perm [g.1,g.2,val g] := .refl _
  rw [projectForm p,chargeForm p]
  have delta (x : Mask) : changeAt e a x =
      shade x ^^^ (if x == e then shade e ^^^ a else 0) := by
    unfold changeAt
    simp only [beq_iff_eq]
    split
    · subst x; bv_decide
    · simp
  rw [delta,delta,delta]
  unfold parityAt
  cases h : (g.1 == e) <;> cases i : (g.2 == e) <;> cases j : (val g == e) <;> bv_decide

/-- Away from e a gate has to be quiet. At e the other two entries must
give the projection of a description of e of length at most six. -/
def covered (e : Mask) (g : Gate) : Prop :=
  if parityAt e g then Shows e (chargeOf g ^^^ shade e) 6 else chargeOf g = 0
def exceptions (e : Mask) (gs : List Gate) := gs.filter fun g => decide (¬ covered e g)

/-- Any run, any even label, any affine cover of its six-term descriptions. -/
theorem exceptionBound (ok : Run true gs) (o : oddMask e = false)
    (span : ∀ b, Shows e b 6 → b ^^^ a ∈ sums L) :
    3 ≤ L.length + (exceptions e gs).length := by
  let K := (exceptions e gs).map (projectGate (changeAt e a))
  have t : 3 ≤ (L ++ K).length := by
    apply rankWith (f:=changeAt e a) ok
    · intro x m
      exact if_neg (show x ≠ e from fun h => by rw [h,o] at m;contradiction)
    intro g i
    by_cases p : covered e g
    · apply Dense.appL
      rw [effect]
      unfold covered at p
      cases h : parityAt e g <;> rw [h] at p
      · simp only [Bool.false_eq_true,if_false] at p ⊢
        rw [p];exact zero _
      exact span _ p
    exact Dense.appR _ _ (memberSum (List.mem_map.mpr
      ⟨g,List.mem_filter.mpr ⟨i,decide_eq_true p⟩,rfl⟩))
  simpa only [K,List.length_append,List.length_map] using t

theorem outsideSix (ok : Run true gs) (o : oddMask e = false) :
    1 ≤ (exceptions e gs).length := by
  by_cases p : ∃ a, Shows e a 6
  · obtain ⟨a,k⟩ := p
    obtain ⟨L,l,h⟩ := SixBall.plane k
    have t := exceptionBound ok o h
    omega
  have t := exceptionBound (a:=0) (L:=[]) ok o (fun b m => (p ⟨b,m⟩).elim)
  simp only [List.length_nil] at t;omega

theorem twoValues (ok : Run true gs) (o : oddMask e = false)
    (p : ∀ b, Shows e b 6 → b = a ∨ b = c) :
    2 ≤ (exceptions e gs).length := by
  have t := exceptionBound (a:=a) (L:=[c ^^^ a]) ok o (by
    intro b i
    rcases p b i with rfl|rfl
    · rw [BitVec.xor_self];exact zero _
    exact memberSum (by simp))
  simp only [List.length_cons,List.length_nil] at t;omega

theorem oneValue (ok : Run true gs) (o : oddMask e = false)
    (p : ∀ b, Shows e b 6 → b = a) :
    3 ≤ (exceptions e gs).length := by
  have t := exceptionBound (a:=a) (L:=[]) ok o (by
    intro b i;rw [p b i,BitVec.xor_self];exact zero _)
  simpa using t
end
#print axioms MC.Island.outsideSix
#print axioms MC.Island.twoValues
#print axioms MC.Island.oneValue
end MC.Island
