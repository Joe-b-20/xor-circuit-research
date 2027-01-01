import BridgePacking
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 6500000
variable {gs : List Gate}

theorem impossibleNumbers {q l d a : Nat} {F Z K : Int}
    (m : 6 ≤ q) (u : q ≤ 9) (p : l+d = q) (x : 1 ≤ d) (y : d ≤ 2)
    (v : a ≤ 6) (r : q = 9 → a ≤ 3) (f : F ≤ 7) (j : F+a+2 ≤ 21-(q:Int))
    (z : Z ≤ 3*(l:Int)) (w : Z ≤ 2*(l:Int)+a)
    (i : 204 ≤ 10*(21-(q:Int))+2*F+2*Z+K+2*pairCost d)
    (c : 306+2*(a:Int) ≤ 18*(21-(q:Int))+3*Z+K+3*pairCost d)
    (k : K+2*(((3-d)*l:Nat):Int) ≤ pairCost l+2*(((3-d)*(3-d):Nat):Int)) : False := by
  have h : q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
  have e : d = 1 ∨ d = 2 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl <;>
    have t := Nat.eq_sub_of_add_eq p <;> subst l <;>
    simp only [pairCost] at i c k <;> omega

theorem threePaid (c : Top gs) (lo : 6 ≤ (absent true gs).length) (a : Ample gs) :
    3 ≤ b gs := by
  apply Int.le_of_not_gt;intro w
  have ok := c.ok
  have fr := c.fr
  have b2 : b gs = 2 := by have := twoPaid c lo a;omega
  have d := (squeeze c (by omega) lo).1
  have s := c.hi
  have E := (labelCounts ok.1 fr true).2
  have p : 0 ≤ HH true gs := by unfold HH;omega
  have hi : (absent true gs).length ≤ 9 := by omega
  have pos : 1 ≤ (far gs).length := by
    obtain ⟨_,_,e,m,_⟩ := clash ok (by omega)
    exact List.length_pos_of_mem m
  have r : (absent true gs).length = 9 → (saturated true gs (absent true gs)).length ≤ 3 := by
    intro eq
    have k : ((saturated true gs (absent true gs)).length:Int) ≤ 3 :=
      (Lane.budget ok.1 fr (c.tight (by omega))).1
    omega
  let H := helpers true gs
  have A : (engaged true gs (absent true gs)).length ≤ (close gs).length :=
    subLen (((evenND fr).filter _).filter _) fun _ i =>
      List.mem_filter.mpr ⟨(List.mem_filter.mp i).1,decide_eq_true (four i)⟩
  have L := Lane.laneEngaged ok.1 fr true
  have O := PrivateHelper.available ok.1 fr true
  have n := minimumContacts ok fr
  have h := helpCount ok fr
  have len := c.len
  have x := c.eq
  have j := shadowCount gs
  have jb := shadowBound ok (by omega)
  have fb := fullBudget ok.1 fr true
  have eq := (labelCounts ok.1 fr true).1
  have U := separateRows ok.1 fr hi (by omega) (H:=H) (List.Subset.refl _)
  have V := occupied ok.1 fr (show (close gs).Nodup from (aND fr).filter _)
  have W := packOnSize (H:=helpers true gs) (t:=true) ok.1 fr ((ndOdd fr).filter _) (List.Subset.refl _)
    (show (far gs).Nodup from (aND fr).filter _)
  have B := neighborhoodBill ok fr a (by omega)
  apply impossibleNumbers (F:=stat true gs isFull) (Z:=stat true gs weightedU)
    (K:=(packOn true gs H (close gs)).length) lo hi (partition gs) pos d (saturationCap ok.1 fr true) r
  all_goals
    simp only [H,stat,b,pairCost] at *
    omega

/-- For a selected transpose with 97 boundary occurrences at length 76,
the absence of helper-helper equations forces three even-even equations. -/
theorem threeEven (c : Top gs) (no : HH true gs = 0) : 3 ≤ Y gs := by
  have eq := (labelCounts c.ok.1 c.fr true).2
  have z : 6 ≤ score true gs := scoreBound c.ok c.fr
  have := threePaid c (by omega) (ample c.ok c.fr c.use no)
  unfold b at this;omega
end
#print axioms MC.Bridge.threeEven
end MC.Bridge
