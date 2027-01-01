import NineCore
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 4600000
noncomputable section
open Classical
variable {gs : List Gate} {h x : Mask} {Q L : Word}

structure Graph (gs : List Gate) : Prop where
  deg : ∀ h ∈ helpers false gs, degree false gs h ≤ 7
  edges : P gs ≤ 60
  missing : 12 ≤ vacancies false gs
  price : P gs + (vacancies false gs : Int) ≤ 72
  room : 2*S gs + (vacancies false gs : Int) + L6 gs (helpers false gs) ≤ 18
  loss : 0 ≤ L6 gs (helpers false gs)

theorem graph (c : Nine gs) : Graph gs := by
  have v := account9 c
  have a := c.caps
  have h := c.h
  have n := c.n
  let H := helpers false gs
  have f : L6 gs H = 18*size gs + 2*full gs + 2*stat false gs plain +
      Five.bill false gs H - 6*hits gs := eqSix _ _
  have p : Five.bill false gs H ≤ Five.limit (num gs) := Five.packing c.ok.1 c.fr false
  rw [c.q,show Five.limit 9 = 62 by decide] at p
  obtain ⟨k,j,_⟩ := local9 c (H:=H) (List.Subset.refl _)
  obtain ⟨d,z⟩ := j (by omega)
  change Five.bill false gs H = P gs at z
  have t : P gs + (vacancies false gs : Int) ≤ 72 := by
    have q : (absent false gs).length = 9 := c.q
    have e := holeCount c.ok.1 c.fr false
    rw [q] at e
    unfold vacancies P;omega
  have w := noSevenOrMore c d
  have u := force12 c d w
  exact ⟨d,by omega,u,t,by change 2*S gs + _ + L6 gs H ≤ 18;omega,k⟩
where
  noSevenOrMore (c : Nine gs) (d : ∀ h ∈ helpers false gs, degree false gs h ≤ 7) :
      10 ≤ vacancies false gs := by
    have l : (absent false gs).length = 9 := c.q
    have n : (absent false gs).Nodup := (evenND c.fr).filter _
    have no : ¬ Five.Clique false gs (absent false gs) := by
      intro k
      obtain ⟨h,m,p⟩ := Five.five_block c.ok.1 c.fr (List.Subset.refl _) n k (by omega)
      have a : absent false gs ⊆ missLinks false gs h := fun _ i => linkMem.mpr ⟨i,p _ i⟩
      have := subLen n a
      have := d _ m
      unfold degree uCount at this;omega
    obtain ⟨L,j,i,u⟩ := Five.deficits c.ok.1 c.fr (List.Subset.refl _) n no
    have := subLen j (ys:=holes false gs (absent false gs)) (fun _ k => (holeMem n).mpr (i _ k))
    unfold vacancies;omega

/-- Four neighbors in one block would make a five-clique. -/
theorem noFour (ok : Run false gs) (fr : Fresh gs) (m : h ∈ helpers false gs)
    (o : x ∈ outside false gs h) : (meetings false gs h x).length ≤ 3 := by
  have nd : (absent false gs).Nodup := (evenND fr).filter _
  have s (y) (my : y ∈ meetings false gs h x) :
      y ∈ absent false gs ∧ Touch gs (core false) h y ∧ Five.Link false gs x y :=
    ⟨(linkMem.mp (List.mem_filter.mp my).1).1,(linkMem.mp (List.mem_filter.mp my).1).2,
      of_decide_eq_true (List.mem_filter.mp my).2⟩
  have n : (x::meetings false gs h x).Nodup := List.nodup_cons.mpr
    ⟨fun j => (ext o).2 (s x j).2.1,(nd.filter _).filter _⟩
  have a : Five.Clique false gs (x::meetings false gs h x) := by
    intro y z i j ne
    rcases List.mem_cons.mp i with rfl|i <;> rcases List.mem_cons.mp j with rfl|j
    · contradiction
    · exact (s _ j).2.2
    · exact (s _ i).2.2.sym
    exact ⟨_,m,(s _ i).2.1,(s _ j).2.1⟩
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨k,mk,z⟩ := Five.five_block ok.1 fr (List.cons_subset.mpr
    ⟨(ext o).1,fun _ i => (s _ i).1⟩) n a (by rw [List.length_cons];omega)
  have ne : h ≠ k := fun v => (ext o).2 (v.symm ▸ z x List.mem_cons_self)
  have u (y) (my : y ∈ meetings false gs h x) := z y (List.mem_cons_of_mem _ my)
  have w := (List.nodup_cons.mp n).2
  generalize meetings false gs h x = J at e w u s
  match J with
  | [] | [_] => simp at e
  | y::t::_ =>
    have r := oneCommon ok.1 fr (helperOk m).1 (helperOk mk).1 ne (helperOk m).2
      (s y (by simp)).2.1 (s t (by simp)).2.1 (u _ (by simp)) (u _ (by simp))
    exact (List.nodup_cons.mp w).1 (by simp [r])

theorem cross (fr : Fresh gs) (h : Mask) :
    2*((outside false gs h).map fun x =>
      (misses false gs (missLinks false gs h) x).length).sum ≤ vacancies false gs := by
  have d : (absent false gs).Nodup := (evenND fr).filter _
  exact block d (d.filter _) (fun _ i => (linkMem.mp i).1) (d.filter _)
    (fun _ i => (ext i).1) (fun _ i j => (ext i).2 (linkMem.mp j).2)

theorem maxBlock (c : Nine gs) (g : Graph gs) (m : h ∈ helpers false gs)
    (v : vacancies false gs ≤ 14) : uCount false gs h ≤ 4 := by
  have l (x) (i : x ∈ outside false gs h) :
      uCount false gs h - 3 ≤ (misses false gs (missLinks false gs h) x).length := by
    have := noFour c.ok c.fr m i
    have := meetSize false gs h x;omega
  have a := Nat.le_trans (Nat.mul_le_mul_left 2 (minimumSum
    (f:=fun x => (misses false gs (missLinks false gs h) x).length) l).1) (cross c.fr h)
  have o : uCount false gs h + (outside false gs h).length = 9 :=
    (outsideSize _ _ _).trans c.q
  have d := g.deg _ m
  unfold degree at d
  apply Nat.le_of_not_gt;intro b
  have cases : uCount false gs h = 5 ∨ uCount false gs h = 6 ∨ uCount false gs h = 7 := by omega
  rcases cases with j|j|j <;> rw [j] at a <;> omega
end
#print axioms MC.Rim.graph
#print axioms MC.Rim.maxBlock
end MC.Rim
