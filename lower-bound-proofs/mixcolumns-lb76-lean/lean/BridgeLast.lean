import BridgeChoice
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 6000000
variable {gs : List Gate}

theorem independentCost (c : Top gs) (s : score true gs = 9) :
    let a := (Lane.loaded true gs).length
    a*(a-1) ≤ (holes true gs (close gs)).length := by
  have n := aND c.fr
  have u : (Lane.loaded true gs).Nodup := n.filter _
  dsimp only;rw [← orderSize]
  apply subLen (orderND u u)
  intro p m
  obtain ⟨i,j,k⟩ := (orderMem u).mp m
  exact (holeMem (show (close gs).Nodup from n.filter _)).mpr
    ⟨loadedShort gs i,loadedShort gs j,k.symm,Lane.independent c.ok.1 c.fr (c.tight s) i j k.symm⟩

theorem denseSix (c : Top gs) (hi : (absent true gs).length ≤ 9) (d : (far gs).length ≤ 3)
    (l : (close gs).length = 6) (few : (holes true gs (close gs)).length < 4) :
    12 ≤ slack4 gs := by
  have n : (close gs).Nodup := (aND c.fr).filter _
  have s : close gs ⊆ absent true gs := fun _ m => (List.mem_filter.mp m).1
  have k : Five.Clique true gs (close gs) := by
    apply Classical.byContradiction;intro no
    obtain ⟨L,nd,p,h⟩ := Five.deficits c.ok.1 c.fr s n no
    have := subLen (ys:=holes true gs (close gs)) nd (fun _ j => (holeMem n).mpr (p _ j))
    omega
  obtain ⟨h,m,u⟩ := Five.five_block c.ok.1 c.fr s n k (by omega)
  have p := subLen (ys:=patch gs h) n (fun x i => linkMem.mpr ⟨i,u x i⟩)
  have := (separateRows c.ok.1 c.fr hi d (H:=helpers true gs)
    (List.Subset.refl _)).2.2.2.2.1 h m (by omega)
  unfold slack4 stat;dsimp only;omega

theorem fourLabels (c : Top gs) (b2 : b gs = 2) (q : (absent true gs).length = 4) :
    (far gs).length ≤ 1 := by
  have ok := c.ok
  have fr := c.fr
  have n := minimumContacts ok fr
  have h := helpCount ok fr
  have len := c.len
  have x := c.eq
  have j := shadowCount gs
  have jb := shadowBound ok (by omega)
  have fb := fullBudget ok.1 fr true
  have eq := labelCounts ok.1 fr true
  have p := partition gs
  have A : (engaged true gs (absent true gs)).length ≤ (close gs).length :=
    subLen (((evenND fr).filter _).filter _) fun _ i =>
      List.mem_filter.mpr ⟨(List.mem_filter.mp i).1,decide_eq_true (four i)⟩
  have L := (Lane.laneEngaged ok.1 fr true).1
  have R := holeCount ok.1 fr true
  rw [q] at R
  have u := Peak.summed ok.1 fr (by omega) (H:=helpers true gs) (List.Subset.refl _)
  simp only [test,decide_eq_true_eq] at u
  have i := u.2.1
  clear u
  have nn := (thinFacts gs (helpers true gs)).1
  simp only [Peak.account,stat,b] at *
  omega

theorem endNumbers {q l d a g : Nat} {F Z K s : Int}
    (m : 4 ≤ q) (u : q ≤ 7) (p : l+d = q) (x : 1 ≤ d)
    (y : d ≤ 3 ∧ (d = 3 → q = 5)) (r : q = 7 → a ≤ 3)
    (f : F ≤ 7) (j : F+a+2 ≤ 21-(q:Int))
    (z : Z ≤ 3*(l:Int)) (w : Z ≤ 2*(l:Int)+a)
    (i : 204+s ≤ 10*(21-(q:Int))+2*F+2*Z+K+2*pairCost d)
    (k : K+g ≤ pairCost l) (nn : 6 ≤ s)
    (t : 3 ≤ a → 2 ≤ g) (v : 4 ≤ a → 6 ≤ g)
    (b : q = 7 → 3 ≤ a → 6 ≤ g) (c : l = 6 → g < 4 → 12 ≤ s) : False := by
  have h : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  have e : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl <;>
    have tl := Nat.eq_sub_of_add_eq p <;> subst l <;>
    simp only [pairCost] at i k <;> omega
end
#print axioms MC.Bridge.denseSix
end MC.Bridge
