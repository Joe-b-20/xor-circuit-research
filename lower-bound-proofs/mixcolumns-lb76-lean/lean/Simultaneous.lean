import SpillBudget
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask}

def bank (F : List Gate) := free F whole
def avail (F L : List Gate) := L.map val ++ bank F
def saved (F : List Gate) (B : Nat → Bool) (M : Mask) (g : Gate) :=
  !wanted F (complement B) g && !live F M g
def paidMix (F : List Gate) (B : Nat → Bool) (M : Mask) (g : Gate) :=
  mixed F B M g && live F M g
def raw (F : List Gate) (g : Gate) := decide (val g ∉ stage F)
def other (F : List Gate) (B : Nat → Bool) (M : Mask) (g : Gate) :=
  onSide F (complement B) g && !(onSide F B g && (val g &&& M == val g))

theorem bankFull (p : Valid F) (u : x ∈ 0 :: stage F) : x ∈ bank F :=
  (outsideOK p whole).2.1 u

theorem payStep (F : List Gate) (B : Nat → Bool) (M : Mask) (g : Gate) :
    (if active F B M g then 1 else 0) + (if other F B M g then 1 else 0) +
    (if saved F B M g then 1 else 0) ≤ (if raw F g then 1 else 0) +
    (if paidMix F B M g then 1 else 0) := by
  have k : active F B M g → other F B M g → paidMix F B M g := by
    intro a b
    obtain ⟨x,h⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨y,t⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨n,r⟩ := of_decide_eq_true x
    have d : val g &&& M ≠ val g := by intro e;simp [x,e] at t
    have u : val g &&& M ≠ 0 := fun e => (of_decide_eq_true h).2.2 (List.mem_cons.mpr (.inl e))
    have s : val g &&& ~~~M ≠ 0 := (show ∀ a b : Mask, a &&& b ≠ a → a &&& ~~~b ≠ 0 by intros; bv_decide) _ _ d
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨acrossIff.mpr ⟨n,r,(of_decide_eq_true y).2⟩,decide_eq_true ⟨u,s⟩⟩,h⟩
  have z : other F B M g → raw F g ∧ ¬ saved F B M g := by
    intro h
    obtain ⟨n,b⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    exact ⟨decide_eq_true n,by simp [saved,wanted,b]⟩
  have y : active F B M g → raw F g ∧ ¬ saved F B M g := by
    intro h
    obtain ⟨n,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨decide_eq_true (of_decide_eq_true n).1,by simp [saved,b]⟩
  have s : saved F B M g → raw F g := by
    intro h;by_cases n : val g ∈ stage F
    · simp [saved,wanted,n] at h
    exact decide_eq_true n
  grind

theorem nextImages (p : Valid F) (w : Window B M)
    (r : containsAll (bank F) L)
    (a : reaches F B (val g) → g.1 &&& M ∈ avail F L ∧ g.2 &&& M ∈ avail F L)
    (b : reaches F (complement B) (val g) → g.1 ∈ avail F L ∧ g.2 ∈ avail F L) :
    ∃ J, containsAll (bank F) J ∧ avail F L ⊆ avail F J ∧
      (reaches F B (val g) → val g &&& M ∈ avail F J) ∧
      (reaches F (complement B) (val g) → val g ∈ avail F J) ∧
      J.length + (if saved F B M g then 1 else 0) ≤
        L.length + (if raw F g then 1 else 0) + (if paidMix F B M g then 1 else 0) := by
  let H := if active F B M g then shift M g :: L else L
  have e : val g &&& M = val (shift M g) := by unfold val shift;bv_decide
  have f : avail F L ⊆ avail F H := by
    unfold H;split
    · exact fun _ m => List.mem_cons_of_mem _ m
    exact List.Subset.refl _
  have h : containsAll (bank F) H := by
    unfold H;split
    next q =>
      obtain ⟨u,v⟩ := a (of_decide_eq_true (Bool.and_eq_true_iff.mp q).1).2
      exact ⟨u,v,r⟩
    exact r
  have use (c : reaches F B (val g)) : val g &&& M ∈ avail F H := by
    by_cases t : active F B M g
    · rw [e,show H = _ from if_pos t];exact List.mem_cons_self
    apply f
    have z (d : val g &&& M ∈ 0::stage F) : val g &&& M ∈ avail F L :=
      List.mem_append.mpr (.inr (bankFull p d))
    by_cases i : val g ∈ stage F
    · apply z;rcases stageProject p w (List.mem_cons_of_mem _ i) with l|l <;> rw [l]
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ i
    by_cases u : g.1 &&& M = 0
    · rw [show val g &&& M = g.2 &&& M by unfold val;bv_decide];exact (a c).2
    by_cases v : g.2 &&& M = 0
    · rw [show val g &&& M = g.1 &&& M by unfold val;bv_decide];exact (a c).1
    exact z (Classical.byContradiction (fun k => t (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨i,c⟩,decide_eq_true ⟨u,v,k⟩⟩)))
  have len : H.length = L.length + (if active F B M g then 1 else 0) := by
    unfold H;split <;> simp
  have price := payStep F B M g
  by_cases q : other F B M g
  · obtain ⟨l,d⟩ := b (of_decide_eq_true (Bool.and_eq_true_iff.mp q).1).2
    rw [if_pos q] at price
    exact ⟨g::H,⟨f l,f d,h⟩,fun _ m => List.mem_cons_of_mem _ (f m),
      fun v => List.mem_cons_of_mem _ (use v),fun _ => List.mem_cons_self,by rw [List.length_cons];omega⟩
  rw [if_neg q] at price
  refine ⟨H,h,f,use,?_,by omega⟩
  intro o
  by_cases v : val g ∈ stage F
  · exact f (List.mem_append.mpr (.inr (bankFull p (List.mem_cons_of_mem _ v))))
  have k : onSide F (complement B) g := decide_eq_true ⟨v,o⟩
  simp [other,k] at q
  exact q.2 ▸ use (of_decide_eq_true q.1).2
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
