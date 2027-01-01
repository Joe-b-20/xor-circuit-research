import Rim
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 3700000
noncomputable section
variable {gs : List Gate} {H : Word}

def six (q r u : Nat) : Int :=
  18 + 2*isFull r u + 2*plain r u + Five.price q u - 6*(r+u : Nat)

theorem unitTest : ∀ q ∈ [8,9], ∀ r ∈ List.range 4, ∀ u ∈ List.range (q+1),
    0 ≤ loss q r u ∧ 0 ≤ six q r u ∧
      ((loss q r u ≤ 10 ∨ (q=9 ∧ six q r u ≤ 4)) → r+u ≤ 6 ∧ Five.price q u = pairCost u) ∧
      (six q r u ≤ 4 → 3 ≤ r+u) ∧
      (loss q r u = 0 → six q r u = 0 → dark r u % 3 = 0) := by decide +kernel

def L4 (gs : List Gate) (H : Word) := total false gs H (loss (num gs))
def L6 (gs : List Gate) (H : Word) := total false gs H (six (num gs))

theorem billsAt (c : Case gs) (sub : H ⊆ helpers false gs) :
    0 ≤ L4 gs H ∧ 0 ≤ L6 gs H ∧
    ((L4 gs H ≤ 10 ∨ (num gs = 9 ∧ L6 gs H ≤ 4)) →
      (∀ h ∈ H, degree false gs h ≤ 6) ∧ Five.bill false gs H = ((usedPairs false gs H).length : Int)) ∧
    (L6 gs H ≤ 4 → ∀ h ∈ H, 3 ≤ degree false gs h) ∧
    (L4 gs H = 0 → L6 gs H = 0 → total false gs H dark % 3 = 0) := by
  induction H with
  | nil => simp [L4,L6,total,Five.bill,usedPairs]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨l,k,a,b,j⟩ := ih s
    have z : num gs ∈ [8,9] := by simpa using c.q
    have y : uCount false gs h ≤ num gs := List.length_filter_le _ _
    have x : rCount false gs h ≤ 3 := (repLimit c.ok.1 c.fr m).1
    obtain ⟨u,v,i,r,t⟩ := unitTest _ z (rCount false gs h) (List.mem_range.mpr (by omega))
      (uCount false gs h) (List.mem_range.mpr (by omega))
    simp only [L4,L6,total_cons] at *
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · intro e
      obtain ⟨d,w⟩ := a (by omega)
      obtain ⟨n,f⟩ := i (by omega)
      refine ⟨?_,?_⟩
      · intro t mt
        rcases List.mem_cons.mp mt with rfl|mt
        · exact n
        exact d _ mt
      unfold num at f
      simp only [Five.bill,total_cons,usedPairs,List.flatMap_cons,List.length_append,
        orderSize,Int.natCast_add] at w ⊢
      rw [f,w];rfl
    · intro e t mt
      rcases List.mem_cons.mp mt with rfl|mt
      · exact r (by omega)
      exact b (by omega) t mt
    intro e f
    rw [Int.add_emod,t (by omega) (by omega),j (by omega) (by omega)]
    decide

theorem eqSix (gs : List Gate) (H : Word) :
    L6 gs H = 18*(H.length : Int) + 2*total false gs H isFull + 2*total false gs H plain +
      Five.bill false gs H - 6*(allContacts false gs H).length := by
  induction H with
  | nil => simp [L6,Five.bill,total,allContacts]
  | cons h H ih =>
    simp only [L6,Five.bill,total_cons,allContacts,List.flatMap_cons,List.length_append,
      List.length_map,Int.natCast_add,List.length_cons,Int.natCast_one,six,num,rCount,uCount] at ih ⊢
    omega

def Z (gs : List Gate) := stat false gs weightedU
def R (gs : List Gate) := stat false gs dark
def K (gs : List Gate) := ((bills false gs).length : Int)
def A (gs : List Gate) := ((busy false gs : Nat) : Int)
def P (gs : List Gate) := ((usedPairs false gs (helpers false gs)).length : Int)
def S (gs : List Gate) := slack false gs

theorem ledger (c : Case gs) :
    0 ≤ S gs ∧ S gs = cost gs + R gs + K gs - 8 ∧
    Z gs ≤ 2*A gs + sat gs ∧ K gs ≤ 2*((num gs : Int)-A gs) ∧ 0 ≤ K gs ∧
    stat false gs plain = Z gs - R gs := by
  have x := globalColors c.ok c.fr
  have y := (laneEngaged c.ok.1 c.fr false).2
  have t := (splitStat false gs).1
  simp only [S,slack,cost,R,Z,K,A,sat,loaded,num,Dense.busy,bills,needBits,wide,
    Bool.false_eq_true,if_false,incidenceRank] at *
  omega

theorem raw (c : Case gs) :
    let H := helpers false gs
    0 ≤ S gs ∧ S gs ≤ 3 ∧ (num gs = 8 → L4 gs H ≤ 6) ∧ (num gs = 9 ∨ HH false gs ≠ 0 → L6 gs H ≤ 4) ∧
    (S gs = 3 → num gs = 8 ∧ (cost gs = 0 ∨ cost gs = 1 ∧ R gs % 3 = 0)) ∧
    Five.bill false gs H ≤ (if num gs = 8 then 48 else 62) ∧
    Five.bill false gs H + 14 ≥ pairCost (num gs) + 2*S gs := by
  let H := helpers false gs
  obtain ⟨l,k,_,_,j⟩ := billsAt c (H:=H) (List.Subset.refl _)
  have w := ledger c
  have f : L4 gs H = 10*size gs + 2*full gs + 2*stat false gs plain +
      Five.bill false gs H - 4*hits gs := lossFormula _ _ _
  have z : L6 gs H = 18*size gs + 2*full gs + 2*stat false gs plain +
      Five.bill false gs H - 6*hits gs := eqSix _ _
  have p : Five.bill false gs H ≤ Five.limit (num gs) := Five.packing c.ok.1 c.fr false
  have n := c.n
  have h := c.h
  have b := c.b
  have i := c.f
  have g := c.light
  have i8 := c.only8
  have valid : 0 ≤ HH false gs ∧ HH false gs ≤ cost gs := by
    have := Y_range gs;unfold cost HH;omega
  change L4 gs H = 0 → L6 gs H = 0 → R gs % 3 = 0 at j
  change 0 ≤ S gs ∧ S gs ≤ 3 ∧ (num gs = 8 → L4 gs H ≤ 6) ∧ (num gs = 9 ∨ HH false gs ≠ 0 → L6 gs H ≤ 4) ∧
    (S gs = 3 → num gs = 8 ∧ (cost gs = 0 ∨ cost gs = 1 ∧ R gs % 3 = 0)) ∧
    Five.bill false gs H ≤ (if num gs = 8 then 48 else 62) ∧
    Five.bill false gs H + 14 ≥ pairCost (num gs) + 2*S gs
  rcases c.q with q|q
  · rw [q,show Five.limit 8 = 48 by decide] at p
    rw [q,if_pos rfl,show pairCost 8 = 56 by decide]
    omega
  rw [q,show Five.limit 9 = 62 by decide] at p
  rw [q,if_neg (by decide),show pairCost 9 = 72 by decide]
  omega
end
#print axioms MC.Rim.raw
end MC.Rim
