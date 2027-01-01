import RimGeometry
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 5500000
noncomputable section
variable {gs : List Gate} {h : Mask}

structure Shape (gs : List Gate) : Prop where
  good : ∀ h ∈ helpers false gs, 3 ≤ degree false gs h ∧ degree false gs h ≤ 6
  price : P gs ≤ if num gs = 8 then 48 else 62
  spare : 2*S gs + (vacancies false gs : Int) ≤ 14

theorem shape (c : Case gs) : Shape gs := by
  obtain ⟨_,_,j,k,_,f,l⟩ := raw c
  obtain ⟨_,_,a,b,_⟩ := billsAt c (H:=helpers false gs) (List.Subset.refl _)
  have q := c.q
  obtain ⟨d,i⟩ := a (by omega)
  rw [i] at f l
  refine ⟨fun h m => ⟨?_,d h m⟩,f,?_⟩
  · by_cases e : HH false gs = 0
    · exact contactFloor c.ok c.fr c.use e m
    exact b (k (Or.inr e)) h m
  have w := holeCount c.ok.1 c.fr false
  unfold vacancies
  unfold pairCost num at l
  omega

theorem smallBlock (c : Case gs) (g : Shape gs) (m : h ∈ helpers false gs)
    (z : rCount false gs h = 0) :
    (S gs ≤ 2 → uCount false gs h ≤ 3) ∧ (S gs = 0 → uCount false gs h ≤ 2) := by
  obtain ⟨L,sp⟩ := splitFloor c.ok c.fr m (fun _ i => (g.good _ i).1) z
  have o : uCount false gs h + (outside false gs h).length = num gs := outsideSize _ _ _
  have v := g.spare
  have d := g.good h m
  unfold degree at d
  have q := c.q
  have w := (ledger c).1
  have cross (k : Nat) : (k : Int) + S gs + 1 ≤ uCount false gs h →
      2*(k*(outside false gs h).length) ≤ vacancies false gs := countCross c.fr sp
  have a := cross 1
  have b := cross 2
  have i := cross 3
  have j := cross 4
  have y := cross 5
  have ex : uCount false gs h = 4 → S gs = 2 → False := by
    intro u e
    exact fourGap c.ok c.fr (show 8 ≤ num gs by omega) (fun _ i => (g.good _ i).2) (by omega) sp u e
  have cases : uCount false gs h = 3 ∨ uCount false gs h = 4 ∨ uCount false gs h = 5 ∨ uCount false gs h = 6 := by omega
  have ex2 : uCount false gs h ≠ 4 ∨ S gs ≠ 2 := by
    by_cases v : uCount false gs h = 4
    · exact Or.inr (ex v)
    exact Or.inl v
  rcases q with q|q <;> rcases cases with e|e|e|e <;> omega
end
#print axioms MC.Rim.smallBlock
end MC.Rim
