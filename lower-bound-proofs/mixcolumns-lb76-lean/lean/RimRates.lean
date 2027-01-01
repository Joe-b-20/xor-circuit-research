import RimFloor
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense MC.PrivateHelper
set_option maxHeartbeats 4500000
noncomputable section
variable {gs : List Gate} {H : Word}

theorem unitRates : ∀ r ∈ List.range 4, ∀ u ∈ List.range 7,
    3 ≤ r+u → r+u ≤ 6 →
    let v := 6*((r+u:Nat):Int) - 18 - pairCost u
    let t := 3*weightedU r u - 2*eligible r u
    0 ≤ dark r u ∧ v ≤ t-2*dark r u ∧
    ((r=0 → u≤3) → v ≤ t-3*dark r u) ∧
    ((r=0 → u≤2) → dark r u = 0 ∧ v ≤ 2*weightedU r u + 2*bonusU r u) := by
  decide +kernel

theorem ratesList (c : Case gs) (g : Shape gs) (s : H ⊆ helpers false gs) :
    let v := 6*((allContacts false gs H).length:Int) - 18*(H.length:Int) -
      ((usedPairs false gs H).length:Int)
    let t := 3*total false gs H weightedU - 2*total false gs H eligible
    let r := total false gs H dark
    0 ≤ r ∧ v ≤ t-2*r ∧ (S gs ≤ 2 → v ≤ t-3*r) ∧
      (S gs = 0 → r = 0 ∧ v ≤ 2*total false gs H weightedU + 2*((fullLabels false gs H).length:Int)) := by
  induction H with
  | nil => simp [total,allContacts,fullLabels,usedPairs]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp s
    have r : rCount false gs h ≤ 3 := (repLimit c.ok.1 c.fr m).1
    have d := g.good _ m
    unfold degree at d
    obtain ⟨a,b,i,j⟩ := unitRates (rCount false gs h) (List.mem_range.mpr (by omega))
      (uCount false gs h) (List.mem_range.mpr (by omega)) d.1 d.2
    have y : ((fullUse false gs h).length : Int) = bonusU (rCount false gs h) (uCount false gs h) := by
      simp only [bonusU,fullUse,rCount,uCount];split <;> simp
    have z := fun e => smallBlock c g m e
    obtain ⟨k,l,n,w⟩ := ih s
    simp only [total_cons,allContacts,fullLabels,usedPairs,List.flatMap_cons,List.length_append,
        List.length_map,orderSize,List.length_cons,Int.natCast_add,Int.natCast_one] at k l n w ⊢
    simp only [rCount,uCount,pairCost] at *
    refine ⟨by omega,by omega,?_,?_⟩
    · intro e
      have := i (fun p => (z p).1 e)
      have := n e
      omega
    intro e
    have := j (fun p => (z p).2 e)
    have := w e
    omega

theorem rates (c : Case gs) (g : Shape gs) :
    let v := 6*hits gs - 18*size gs - P gs
    let t := 3*Z gs - 2*sat gs
    0 ≤ R gs ∧ v ≤ t-2*R gs ∧ (S gs ≤ 2 → v ≤ t-3*R gs) ∧
      (S gs = 0 → R gs = 0 ∧ v ≤ 2*Z gs + 2*A gs) := by
  have a : sat gs ≤ stat false gs eligible := available c.ok.1 c.fr false
  have y : ((fullLabels false gs (helpers false gs)).length:Int) ≤ A gs :=
    Int.ofNat_le.mpr (fullEngaged c.ok.1 c.fr false)
  have t := ratesList c g (List.Subset.refl _)
  simp only [R,P,Z,hits,size,stat] at *
  omega

theorem impossible (c : Case gs) (pos : 1 ≤ cost gs) : False := by
  have g := shape c
  have p := g.price
  have r := rates c g
  have d := ledger c
  have l := (raw c).2.2.2.2.1
  have s := (raw c).2.1
  have b := c.b
  have f := c.light
  have a := c.a
  have h := c.h
  have n := c.n
  rcases c.q with q|q
  · rw [if_pos q] at p
    omega
  rw [if_neg (by omega)] at p
  omega
end
#print axioms MC.Rim.impossible
end MC.Rim
