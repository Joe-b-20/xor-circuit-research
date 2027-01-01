import RimPacking
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense MC.PrivateHelper
set_option maxHeartbeats 5600000
noncomputable section
variable {gs : List Gate} {H : Word}

theorem eightDegrees (c : Case gs) (q : num gs = 8) (b : cost gs = 0)
    (g : Shape gs) (m : h ∈ helpers false gs) :
    rCount false gs h = 0 → uCount false gs h ≤ 4 := by
  intro e
  by_cases a : S gs ≤ 2
  · have := (smallBlock c g m e).1 a;omega
  have w := ledger c
  have l := (raw c).2.2.2.2.2.1
  rw [if_pos q] at l
  have f : L4 gs (helpers false gs) = 10*size gs + 2*full gs + 2*stat false gs plain +
      Five.bill false gs (helpers false gs) - 4*hits gs := lossFormula _ _ _
  have := c.h
  have := c.n
  have := c.f
  let T := (helpers false gs).erase h
  have k := (billsAt c (H:=T) (fun _ i => List.mem_of_mem_erase i)).1
  have j : L4 gs (helpers false gs) =
      loss 8 (rCount false gs h) (uCount false gs h) + L4 gs T := by
    have i := permInt ((List.perm_cons_erase m).map (fun v =>
      loss (num gs) (rCount false gs v) (uCount false gs v)))
    simp only [L4,total,List.map_cons,List.sum_cons,q,T] at i ⊢
    exact i
  have r := (lossAt c.ok.1 c.fr (t:=false) (by change num gs ∈ _;rw [q];decide) m)
  change 0 ≤ loss (num gs) (rCount false gs h) (uCount false gs h) ∧ _ at r
  have z : (absent false gs).length = 8 := q
  rw [q,z] at r
  have l₀ : loss 8 (rCount false gs h) (uCount false gs h) = 0 := by omega
  have l₁ := (r.2 (by omega)).2.2 (by have := g.good h m;unfold degree at this;omega)
  split at l₁ <;> omega

def quad (r u : Nat) : Int := if r=0 ∧ u=4 then 1 else 0

theorem eighth : ∀ r ∈ List.range 4, ∀ u ∈ List.range 7,
    3 ≤ r+u → r+u ≤ 6 → (r=0 → u≤4) →
    6*((r+u:Nat):Int) - 18 - pairCost u ≤ 3*weightedU r u - 2*eligible r u - 3*dark r u + 3*quad r u ∧
    (dark r u - quad r u)%2 = 0 ∧ ((r=0 → u≤3) → quad r u = 0) := by decide +kernel

theorem eightList (c : Case gs) (q : num gs = 8) (b : cost gs = 0)
    (g : Shape gs) (s : H ⊆ helpers false gs) :
    let v := 6*((allContacts false gs H).length:Int) - 18*(H.length:Int) -
      ((usedPairs false gs H).length:Int)
    let t := 3*total false gs H weightedU - 2*total false gs H eligible
    let r := total false gs H dark
    let j := ((quads gs H).length:Int)
    v ≤ t-3*r+3*j ∧ (r-j)%2 = 0 ∧ (S gs ≤ 2 → j = 0) := by
  induction H with
  | nil => simp [total,allContacts,usedPairs,quads]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp s
    have r : rCount false gs h ≤ 3 := (repLimit c.ok.1 c.fr m).1
    have d := g.good _ m
    unfold degree at d
    obtain ⟨a,i,j⟩ := eighth (rCount false gs h) (List.mem_range.mpr (by omega))
      (uCount false gs h) (List.mem_range.mpr (by omega)) d.1 d.2 (eightDegrees c q b g m)
    have y : ((quads gs (h::H)).length:Int) =
        quad (rCount false gs h) (uCount false gs h) + ((quads gs H).length:Int) := by
      simp only [quads,quad,List.filter_cons,decide_eq_true_eq]
      split <;> simp <;> omega
    have z : S gs ≤ 2 → quad (rCount false gs h) (uCount false gs h) = 0 :=
      fun u => j (fun e => (smallBlock c g m e).1 u)
    obtain ⟨k,l,n⟩ := ih s
    simp only [total_cons,allContacts,usedPairs,List.flatMap_cons,List.length_append,
        List.length_map,orderSize,List.length_cons,Int.natCast_add,Int.natCast_one] at k l n ⊢
    simp only [rCount,uCount,pairCost] at *
    omega

theorem eightEnd (c : Case gs) (q : num gs = 8) (b : cost gs = 0) :
    S gs = 0 ∧ R gs = 0 ∧ K gs = 8 ∧ A gs = 4 ∧
    (vacancies false gs : Int) ≤ 8 + sat gs ∧ sat gs ≤ 3 := by
  have g := shape c
  have p := g.price
  rw [if_pos q] at p
  have l : 6*hits gs - 18*size gs - P gs ≤
      3*Z gs - 2*sat gs - 3*R gs + 3*((quads gs (helpers false gs)).length:Int) ∧
      (R gs-((quads gs (helpers false gs)).length:Int))%2 = 0 ∧
      (S gs ≤ 2 → ((quads gs (helpers false gs)).length:Int) = 0) := by
    have a : sat gs ≤ stat false gs eligible := available c.ok.1 c.fr false
    have y := eightList c q b g (List.Subset.refl _)
    simp only [R,P,Z,hits,size,stat] at *
    omega
  have i := countQuads c q
  have a := c.a
  have h := c.h
  have n := c.n
  have w := ledger c
  have z : S gs = 0 := by omega
  have r := (rates c g).2.2.2 z
  have t : (vacancies false gs : Int) + P gs ≤ 56 := by
    have o := holeCount c.ok.1 c.fr false
    unfold num at q
    rw [q] at o
    unfold P vacancies
    omega
  omega
end
#print axioms MC.Rim.eightEnd
end MC.Rim
