import FlowShift
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

def broad (F : List Gate) := (affected F).filter fun r => decide (¬Single F (atBlock r))
def minimum (F : List Gate) (r : Nat) :=
  if crosses F r then if Single F (atBlock r) then 2 else 3 else 0
def credit (F : List Gate) (r : Nat) := max (minimum F r) (loss F (atBlock r) seeAt)

theorem counted (p : Valid F) (r) : Earns F r (minimum F r) := by
  unfold minimum;split
  next a =>
    split
    · exact superTwo p a
    next b => exact third p a b
  exact ⟨_,ordinary p _,Nat.zero_le _⟩

theorem priced (p : Valid F) :
    88 + (blocks.map (credit F)).sum ≤ routedCost F := by
  apply additive p _;intro r
  rw [credit]
  by_cases h : minimum F r ≤ loss F (atBlock r) seeAt
  · rw [Nat.max_eq_right h]
    exact ⟨_,ordinary p _,Nat.le_refl _⟩
  rw [Nat.max_eq_left (by omega)];exact counted p r

theorem extra (p : Valid F) :
    88 + 2*(affected F).length + (broad F).length ≤ routedCost F := by
  have z := additive p _ (counted p)
  have a : (blocks.map (minimum F)).sum = 2*(affected F).length + (broad F).length := by
    unfold broad affected
    generalize blocks = L
    induction L with
    | nil => rfl
    | cons r L ih =>
      rw [List.map_cons,List.sum_cons,ih,minimum,List.filter_cons]
      by_cases c : crosses F r
      · rw [if_pos c,if_pos (decide_eq_true c),List.length_cons,List.filter_cons]
        by_cases v : Single F (atBlock r)
        · rw [if_pos v,if_neg (fun a => (of_decide_eq_true a : ¬Single F (atBlock r)) v)];omega
        rw [if_neg v,if_pos (decide_eq_true v),List.length_cons];omega
      rw [if_neg c,if_neg (fun a => c (of_decide_eq_true a))];omega
  omega

def Hard (F : List Gate) (r : Nat) := ∀ f, Legal F (atBlock r) f →
  loss F (atBlock r) f < frequency F r

theorem bottleneck (p : Valid F) (l : F.length ≤ 87) :
    ∃ r ∈ affected F, Hard F r ∧ 3 ≤ frequency F r ∧
      (frequency F r = 3 → Tight F (atBlock r) ∧ Single F (atBlock r)) := by
  have x : ∃ r, ¬Earns F r (frequency F r) := by
    apply Classical.byContradiction;intro n
    have h (r) : Earns F r (frequency F r) := Classical.byContradiction fun u => n ⟨r,u⟩
    have y := additive p _ h
    rw [sumFrequency p] at y
    have := Routes.balance F;omega
  obtain ⟨r,u⟩ := x
  have hard : Hard F r := fun f h => Nat.lt_of_not_ge fun w => u ⟨f,h,w⟩
  have d := hard _ (ordinary p _)
  obtain ⟨v,e⟩ := List.exists_mem_of_length_pos (show 0 < frequency F r by omega)
  obtain ⟨m,k⟩ := List.mem_filter.mp e
  have a : v = r := beq_iff_eq.mp k
  subst v
  have y := (itemize p).2 m
  have c := of_decide_eq_true (List.mem_filter.mp y).2
  obtain ⟨f,h,b⟩ := superTwo p c
  have := hard _ h
  refine ⟨r,y,hard,by omega,?_⟩
  intro eq
  have t : Tight F (atBlock r) := fun g z => by have := hard _ z;omega
  exact ⟨t,channel p t rfl c⟩

theorem threePerBlock (p : Valid F) (m : ∀ r ∈ affected F, frequency F r ≤ 3)
    (n : ∀ r ∈ affected F, frequency F r = 3 → ¬Single F (atBlock r)) :
    88 ≤ F.length := by
  apply Nat.le_of_not_gt;intro b
  obtain ⟨r,a,_,d,e⟩ := bottleneck p (by omega)
  have f := m _ a
  exact n _ a (by omega) (e (by omega)).2

#print axioms extra
#print axioms bottleneck
#print axioms threePerBlock

end
end MC.Cut.Strip.Flow
