import NineSplit
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense MC.PrivateHelper
set_option maxHeartbeats 5600000
noncomputable section
variable {gs : List Gate} {H : Word}

theorem ninth : ∀ r ∈ List.range 4, ∀ u ∈ List.range 8,
    3 ≤ r+u → r+u ≤ 7 → (r=0 → u≤4) →
    6*((r+u:Nat):Int) - 18 - pairCost u ≤ 3*weightedU r u - 2*eligible r u - 3*dark r u + 3*quad r u ∧
    (dark r u - quad r u)%2 = 0 ∧ ((r=0 → u≤3) → quad r u = 0) := by decide +kernel

theorem nineList (c : Nine gs) (g : Graph gs) (s : H ⊆ helpers false gs) :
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
    have d := And.intro (c.low _ m) (g.deg _ m)
    unfold degree at d
    obtain ⟨a,i,j⟩ := ninth (rCount false gs h) (List.mem_range.mpr (by omega))
      (uCount false gs h) (List.mem_range.mpr (by omega)) d.1 d.2 (fun z => (dark9 c g m z).1)
    have y : ((quads gs (h::H)).length:Int) =
        quad (rCount false gs h) (uCount false gs h) + ((quads gs H).length:Int) := by
      simp only [quads,quad,List.filter_cons,decide_eq_true_eq]
      split <;> simp <;> omega
    have z : S gs ≤ 2 → quad (rCount false gs h) (uCount false gs h) = 0 :=
      fun u => j (fun e => (dark9 c g m e).2.1 u)
    obtain ⟨k,l,n⟩ := ih s
    simp only [total_cons,allContacts,usedPairs,List.flatMap_cons,List.length_append,
        List.length_map,orderSize,List.length_cons,Int.natCast_add,Int.natCast_one] at k l n ⊢
    simp only [rCount,uCount,pairCost] at *
    omega


def quadN (gs : List Gate) := ((quads gs (helpers false gs)).length : Int)

theorem nineRate (c : Nine gs) (g : Graph gs) :
    6*hits gs - 18*size gs - P gs ≤ 3*Z gs - 2*sat gs - 3*R gs + 3*quadN gs ∧
    (R gs-quadN gs)%2 = 0 ∧ (S gs ≤ 2 → quadN gs = 0) := by
  have a : sat gs ≤ stat false gs eligible := available c.ok.1 c.fr false
  have y := nineList c g (List.Subset.refl _)
  simp only [R,P,Z,hits,size,stat,quadN] at *
  omega

theorem sevenRemains (v₀ : Four gs) (c₀ : Nine gs)
    (d₀ : ∀ h ∈ helpers false gs, degree false gs h ≤ 6) :
    16 ≤ vacancies false gs := by
  let Q := absent false gs
  have n : Q.Nodup := (evenND c₀.fr).filter _
  have sub := v₀.sub
  have q : Q.length = 9 := c₀.q
  obtain ⟨a,ma,b,mb,c,mc,d,md,nd,ab,ac,ad,bc,bd⟩ := twoFree v₀
  have aQ : a ∈ Q := sub ma
  have i : [b,c,d] ⊆ Q := by simp [show b ∈ Q from sub mb,show c ∈ Q from sub mc,show d ∈ Q from sub md]
  have w := List.nodup_cons.mp nd
  have low := remove (t:=false) (gs:=gs) n aQ w.2 i w.1 (by
    intro x j
    simp only [List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl|rfl <;> assumption)
  have j : [b,c,d] ⊆ Q.erase a := fun x m =>
    (List.mem_erase_of_ne (show x ≠ a from fun e => w.1 (e ▸ m))).mpr (i m)
  obtain ⟨bj,u⟩ := List.cons_subset.mp j
  obtain ⟨v,k⟩ := List.nodup_cons.mp w.2
  have mid := remove (t:=false) (gs:=gs) (n.erase a) bj k u v (by
    intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> assumption)


  have qa := List.length_erase_of_mem aQ
  have qb := List.length_erase_of_mem bj
  have hi := noSeven c₀.ok.1 c₀.fr d₀ (Q:=(Q.erase a).erase b)
    (fun _ m => List.mem_of_mem_erase (List.mem_of_mem_erase m))
    ((n.erase a).erase b) (by omega)
  simp only [List.length_nil,List.length_cons] at low mid
  change 16 ≤ (holes false gs Q).length
  omega

theorem free9 (c : Nine gs) (g : Graph gs) (s : S gs = 0) : False := by
  have no (h) (m : h ∈ helpers false gs) (z : rCount false gs h = 0) : False :=
    (dark9 c g m z).2.2 s
  have d0 : R gs = 0 := by
    suffices ∀ H : Word, H ⊆ helpers false gs → total false gs H dark = 0 from
      this _ (List.Subset.refl _)
    intro H sub
    induction H with
    | nil => rfl
    | cons h H ih =>
      obtain ⟨m,b⟩ := List.cons_subset.mp sub
      rw [total_cons,ih b,dark,if_neg (no h m),Int.add_zero]
  have b := c.b
  have j := nineRate c g
  have h := c.h
  have w := account9 c
  have n := c.n
  have a := c.caps
  have := g.edges
  have := g.price
  have k : K gs = 8 := by omega
  have i : A gs = 5 := by omega
  have v : (vacancies false gs : Int) ≤ 12 + sat gs := by omega
  obtain ⟨J,len,span⟩ := fund (L:=bills false gs) c.ok (List.Subset.refl _)
    (fun h m z => False.elim (no h m z))
  unfold cost at b
  rw [List.eq_nil_of_length_eq_zero (show J.length = 0 by omega),List.nil_append] at span
  have l : Dense.busy false gs + (pale gs).length = num gs :=
    Five.splitLength _ (fun e => decide (neighbors false gs e ≠ []))
  unfold A at i
  unfold K at k
  rw [c.q] at l
  have four : (pale gs).length = 4 := by omega
  have nd : (absent false gs).Nodup := (evenND c.fr).filter _
  have z : Four gs := ⟨nd.filter _,four,fun _ j => (List.mem_filter.mp j).1,
    allHeavy c.ok c.fr (by omega),span,by omega⟩

  have m := manyHoles z c.ok c.fr
  have x : sat gs ≤ 0 := by omega
  have t := eqSix gs (helpers false gs)
  change L6 gs (helpers false gs) = 18*size gs + 2*full gs + 2*stat false gs plain +
      Five.bill false gs (helpers false gs) - 6*hits gs at t
  have y : Five.bill false gs (helpers false gs) ≤ P gs := (Five.rebates _ _ _).1
  have d := (local9 c (List.Subset.refl _)).2.2 (by omega)
  have := sevenRemains z c d
  omega

theorem tight (c : Nine gs) (g : Graph gs) :
    S gs = 3 ∧ vacancies false gs = 12 ∧ P gs = 60 ∧
    L6 gs (helpers false gs) = 0 ∧ hits gs = 54 ∧ 3 ≤ quadN gs ∧
    full gs + sat gs = 8 ∧ Z gs = 2*A gs + sat gs ∧ K gs = 2*(9-A gs) := by
  have a := account9 c
  have b := nineRate c g
  have n := c.n
  have h := c.h
  have f := c.caps
  have v := g.room
  have p := g.price
  have m := g.missing
  have r := g.loss
  have i : S gs ≠ 0 := free9 c g
  have j : S gs = 3 := by omega
  have t : L6 gs (helpers false gs) = 18*size gs + 2*full gs + 2*stat false gs plain +
      Five.bill false gs (helpers false gs) - 6*hits gs := eqSix _ _
  have y : Five.bill false gs (helpers false gs) ≤ P gs := (Five.rebates _ _ _).1
  omega
end
#print axioms MC.Rim.tight
end MC.Rim
