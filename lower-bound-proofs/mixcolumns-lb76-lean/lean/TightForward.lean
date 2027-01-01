import FiveCases
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 1600000
noncomputable section
variable {t : Bool} {gs : List Gate} {H : Word}

def howMany (t : Bool) (gs : List Gate) (H : Word) (d : Nat) :=
  (H.filter fun h => degree t gs h == d).length

theorem histogram (good : ∀ h ∈ H, 3 ≤ degree t gs h ∧ degree t gs h ≤ 5) :
    howMany t gs H 3 + howMany t gs H 4 + (five t gs H).length = H.length ∧
    (allContacts t gs H).length + howMany t gs H 3 = 4*H.length + (five t gs H).length := by
  induction H with
  | nil => simp [howMany,allContacts,five]
  | cons h H ih =>
    have k := good h List.mem_cons_self
    specialize ih (fun u m => good _ (List.mem_cons_of_mem _ m))
    have eq : (allContacts t gs (h::H)).length = degree t gs h + (allContacts t gs H).length := by
      simp [allContacts,degree,rCount,uCount,Nat.add_assoc]
    rw [eq]
    have s : degree t gs h = 3 ∨ degree t gs h = 4 ∨ degree t gs h = 5 := by omega
    unfold howMany five at *
    rcases s with j|j|j <;> simp [j] <;> omega

/-- For the forward alternative with two even-even gates, the entire
contact-degree histogram and the number of linked pairs are fixed. -/
theorem tight (ok : Run false gs) (fr : Fresh gs) (f : ForwardCase gs)
    (b : Strict false gs) (y : Y gs = 2) :
    let H := helpers false gs
    H.length = 12 ∧ howMany false gs H 3 = 0 ∧ howMany false gs H 4 = 10 ∧
    (five false gs H).length = 2 ∧ (allContacts false gs H).length = 50 ∧
    (usedPairs false gs H).length = 48 ∧
    ((stat false gs isFull = 6 ∧ (loaded false gs).length = 2) ∨
      (stat false gs isFull = 7 ∧ (loaded false gs).length = 1)) := by
  have h := histogram b.1
  have m := minimumContacts ok fr
  unfold ForwardCase at f
  simp only [Strict,limitS,limitF,Bool.false_eq_true,if_false] at b
  dsimp only
  omega
end
#print axioms MC.Lane.histogram
#print axioms MC.Lane.tight
end MC.Lane
