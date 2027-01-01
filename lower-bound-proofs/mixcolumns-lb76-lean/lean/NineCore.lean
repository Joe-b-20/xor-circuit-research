import RimFour
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 5200000
noncomputable section
open Classical
variable {gs : List Gate} {H Q W : Word} {F T : List Gate} {e a : Int} {x : Mask}

structure Nine (gs : List Gate) : Prop where
  ok : Run false gs
  fr : Fresh gs
  q : num gs = 9
  b : cost gs = 0
  n : 54 ≤ hits gs
  h : size gs = 13
  low : ∀ h ∈ helpers false gs, 3 ≤ degree false gs h
  caps : sat gs ≤ 2 ∧ full gs ≤ 7 ∧ full gs + 2*sat gs ≤ 10

theorem rigid (p : Stable F T e a) (n : F.length = 76) (x : X F = score false F + 22) :
    Nine F ∧ score false F = 9 ∧ X F = 31 ∧ Y F = 0 ∧ HH false F = 0 := by
  obtain ⟨q,_,_,u⟩ := range p n x
  have v : cost F = 0 := by
    have y := (Y_range F).1
    have k : 0 ≤ cost F := by unfold cost HH;omega
    exact Int.le_antisymm (Int.le_of_not_gt fun l => impossible (u (.inl (by omega))) (by omega)) k
  have q9 : num F = 9 := q.resolve_left (fun r => closeEight (u (.inr r)) r v)
  have ok := p.forward
  have fr := freshLeast ok p.minimum
  have z := (Y_range F).1
  have d : 0 ≤ HH false F := by unfold HH;omega
  have i := labelCounts ok.1 fr false
  have g := helpCount ok fr
  have f := fullBudget ok.1 fr false
  have j := Ten.reverseLimits p n
  have l := Ten.both p n
  have b := v
  unfold cost at b
  have m := q9
  unfold num at m
  have small : overflowAt false F ≤ 1 := by omega
  have w : sat F ≤ 2 ∧ full F + 2*sat F ≤ 10 := budget ok.1 fr small
  refine ⟨⟨ok,fr,q9,v,?_,?_,fun _ r => contactFloor ok fr p.frontUse (by omega) r,?_⟩,
    by omega,by omega,by omega,by omega⟩
  · have := minimumContacts ok fr
    unfold hits;omega
  · unfold size;omega
  unfold full at *
  omega

theorem account9 (c : Nine gs) :
    0 ≤ S gs ∧ S gs = R gs + K gs - 8 ∧ Z gs ≤ 2*A gs + sat gs ∧
    K gs ≤ 2*(9-A gs) ∧ 0 ≤ K gs ∧ stat false gs plain = Z gs - R gs := by
  have x := globalColors c.ok c.fr
  have y := (laneEngaged c.ok.1 c.fr false).2
  have t := (splitStat false gs).1
  have b := c.b
  have q := c.q
  simp only [S,slack,cost,R,Z,K,A,sat,loaded,num,Dense.busy,bills,needBits,wide,
    Bool.false_eq_true,if_false,incidenceRank] at *
  omega

theorem small9 : ∀ r ∈ List.range 4, ∀ u ∈ List.range 10,
    0 ≤ six 9 r u ∧ (six 9 r u ≤ 8 → r+u ≤ 7 ∧ Five.price 9 u = pairCost u) ∧
    (six 9 r u ≤ 4 → r+u ≤ 6) := by decide +kernel

theorem local9 (c : Nine gs) (sub : H ⊆ helpers false gs) :
    0 ≤ L6 gs H ∧ (L6 gs H ≤ 8 →
      (∀ h ∈ H, degree false gs h ≤ 7) ∧ Five.bill false gs H = ((usedPairs false gs H).length:Int)) ∧
    (L6 gs H ≤ 4 → ∀ h ∈ H, degree false gs h ≤ 6) := by
  induction H with
  | nil => simp [L6,total,Five.bill,usedPairs]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨l,a,b⟩ := ih s
    have z := c.q
    have y : uCount false gs h ≤ num gs := List.length_filter_le _ _
    have x : rCount false gs h ≤ 3 := (repLimit c.ok.1 c.fr m).1
    obtain ⟨u,i,r⟩ := small9 (rCount false gs h) (List.mem_range.mpr (by omega))
      (uCount false gs h) (List.mem_range.mpr (by omega))
    simp only [L6,total_cons,z] at l a b ⊢
    refine ⟨by omega,?_,?_⟩
    · intro e
      obtain ⟨d,w⟩ := a (by omega)
      obtain ⟨n,f⟩ := i (by omega)
      refine ⟨?_,?_⟩
      · intro t mt
        rcases List.mem_cons.mp mt with rfl|mt
        · exact n
        exact d _ mt
      unfold num at z
      simp only [Five.bill,total_cons,usedPairs,List.flatMap_cons,List.length_append,
        orderSize,Int.natCast_add,z] at w ⊢
      rw [f,w];rfl
    intro e t mt
    rcases List.mem_cons.mp mt with rfl|mt
    · exact r (by omega)
    exact b (by omega) t mt

theorem rest9 (c : Nine gs) (d : ∀ h ∈ helpers false gs, degree false gs h ≤ 7)
    (s : Q ⊆ absent false gs) (n : Q.Nodup) (l : Q.length = 8) :
    8 ≤ (holes false gs Q).length := by
  have no : ¬ Five.Clique false gs Q := by
    intro k
    obtain ⟨h,m,p⟩ := Five.five_block c.ok.1 c.fr s n k (by omega)
    have a : Q ⊆ missLinks false gs h := fun _ i => linkMem.mpr ⟨s i,p _ i⟩
    have := subLen n a
    have := d _ m
    unfold degree uCount at this;omega
  obtain ⟨L,j,i,u⟩ := Five.deficits c.ok.1 c.fr s n no
  have := subLen j (ys:=holes false gs Q) (fun _ k => (holeMem n).mpr (i _ k))
  omega

theorem vertex9 (c : Nine gs) (d : ∀ h ∈ helpers false gs, degree false gs h ≤ 7)
    (mx : x ∈ absent false gs) (w : W.Nodup) (s : W ⊆ absent false gs) (o : x ∉ W)
    (no : ∀ y ∈ W, ¬ Five.Link false gs x y) :
    2*W.length + 8 ≤ vacancies false gs := by
  have n : (absent false gs).Nodup := (evenND c.fr).filter _
  have q : (absent false gs).length = 9 := c.q
  have r := remove n mx w s o no
  have u := rest9 c d (Q:=(absent false gs).erase x) (fun _ i => List.mem_of_mem_erase i)
    (n.erase x) (by rw [List.length_erase_of_mem mx,q])
  unfold vacancies;omega

theorem force12 (c : Nine gs) (d : ∀ h ∈ helpers false gs, degree false gs h ≤ 7)
    (k : 10 ≤ vacancies false gs) : 12 ≤ vacancies false gs := by
  apply Nat.le_of_not_gt
  intro bad
  let V := absent false gs
  have n : V.Nodup := (evenND c.fr).filter _
  have l : (holes false gs V).length ≤ V.length := by
    refine numberBy ((orderND n n).filter _) (fun p x => p.1 = x) ?_ ?_
    · intro p i
      exact ⟨_,((holeMem n).mp i).1,rfl⟩
    rintro ⟨x,y⟩ i ⟨u,z⟩ j v rfl' rfl''
    change x = v at rfl'
    change u = v at rfl''
    subst u;subst v
    obtain ⟨a,b,e,f⟩ := (holeMem n).mp i
    obtain ⟨_,g,t,w⟩ := (holeMem n).mp j
    by_cases eq : y = z
    · rw [eq]
    have := vertex9 c d a (W:=[y,z]) (by simp [eq]) (by simp [show y ∈ absent false gs from b,show z ∈ absent false gs from g])
      (by simp [show x ≠ y from e,show x ≠ z from t]) (by
        intro l m;rcases List.mem_cons.mp m with rfl|m
        · exact f
        rw [List.mem_singleton.mp m];exact w)
    simp only [List.length_cons,List.length_nil] at this
    omega
  have q : V.length = 9 := c.q
  change 10 ≤ (holes false gs V).length at k
  omega
end
#print axioms MC.Rim.rigid
end MC.Rim
