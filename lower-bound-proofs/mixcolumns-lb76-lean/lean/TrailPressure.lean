import TrailLocal
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

def branchBlocks (F : List Gate) :=
  (affected F).filter fun r => decide (¬Single F (atBlock r) ∨ Forked F r)
def guaranteed (F : List Gate) (r : Nat) :=
  if crosses F r then if ¬Single F (atBlock r) ∨ Forked F r then 3 else 2 else 0

theorem floorIn (p : Valid F) (r : Nat) : CanSave F r (guaranteed F r) := by
  rw [guaranteed];split
  next l =>
    split
    next a =>
      rcases a with a|a
      · exact oldCredit p (third p l a)
      exact localFork p a
    exact oldCredit p (superTwo p l)
  exact oldCredit p ⟨_,Flow.ordinary p _,Nat.zero_le _⟩

theorem pressure (p : Valid F) :
    88 + 2*(affected F).length + (branchBlocks F).length ≤ routedCost F := by
  have z := aggregate p _ (floorIn p)
  have a : (blocks.map (guaranteed F)).sum =
      2*(affected F).length + (branchBlocks F).length := by
    unfold branchBlocks affected
    generalize blocks = L
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.map_cons,List.sum_cons,ih,guaranteed,List.filter_cons]
      by_cases c : crosses F i
      · rw [if_pos c,if_pos (decide_eq_true c),List.length_cons,List.filter_cons]
        by_cases v : ¬Single F (atBlock i) ∨ Forked F i
        · rw [if_pos v,if_pos (decide_eq_true v),List.length_cons];omega
        rw [if_neg v,if_neg (fun w => v (of_decide_eq_true w))];omega
      rw [if_neg c,if_neg (fun a => c (of_decide_eq_true a))];omega
  omega

/-- Any small circuit leaves a block where even arbitrary replacement programs
cannot save all the excess charges allocated to that block. -/
def Shortage (F : List Gate) (r : Nat) := ¬CanSave F r (frequency F r)
theorem deficit (p : Valid F) (l : F.length ≤ 87) :
    ∃ r ∈ affected F, Shortage F r ∧ Hard F r ∧ 3 ≤ frequency F r ∧
      (frequency F r = 3 → Tight F (atBlock r) ∧ Single F (atBlock r) ∧ ¬Forked F r) := by
  have x : ∃ r, Shortage F r := by
    apply Classical.byContradiction;intro n
    have h (r) : CanSave F r (frequency F r) := Classical.byContradiction fun u => n ⟨r,u⟩
    have y := aggregate p _ h
    rw [sumFrequency p] at y
    have := Routes.balance F;omega
  obtain ⟨r,u⟩ := x
  have hard : Hard F r := fun f h => Nat.lt_of_not_ge fun w => u (oldCredit p ⟨f,h,w⟩)
  have d := hard _ (Flow.ordinary p _)
  obtain ⟨v,e⟩ := List.exists_mem_of_length_pos (show 0 < frequency F r by omega)
  obtain ⟨m,k⟩ := List.mem_filter.mp e
  have a : v = r := beq_iff_eq.mp k
  subst v
  have y := (itemize p).2 m
  have c := of_decide_eq_true (List.mem_filter.mp y).2
  obtain ⟨f,h,b⟩ := superTwo p c
  have := hard _ h
  refine ⟨r,y,u,hard,by omega,?_⟩
  intro eq
  have t : Tight F (atBlock r) := fun g z => by have := hard _ z;omega
  exact ⟨t,channel p t rfl c,fun a => u (by rw [eq];exact localFork p a)⟩

theorem threeInEach (p : Valid F) (m : ∀ r ∈ affected F, frequency F r ≤ 3)
    (n : ∀ r ∈ affected F, frequency F r = 3 → ¬Single F (atBlock r) ∨ Forked F r) :
    88 ≤ F.length := by
  apply Nat.le_of_not_gt;intro b
  obtain ⟨r,a,_,_,d,e⟩ := deficit p (by omega)
  have eq := Nat.le_antisymm (m _ a) d
  exact (n r a eq).elim (fun v => v (e eq).2.1) (e eq).2.2
#print axioms pressure
#print axioms deficit

end
end MC.Cut.Strip.Trail
