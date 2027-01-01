import BridgeDouble
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 5500000
variable {gs : List Gate}

/-- Numerical conditions at the top of the current transpose range. -/
structure Top (gs : List Gate) : Prop where
  ok : Run true gs
  fr : Fresh gs
  use : NoLeaf true gs
  len : gs.length = 76
  eq : X gs = score true gs + 21
  hi : score true gs ≤ 9
  tight : score true gs = 9 → overflowAt true gs ≤ 1

theorem lowerBill (c : Top gs) :
    let q := (absent true gs).length
    let l := (close gs).length
    let a := (saturated true gs (absent true gs)).length
    let cost := 354 + 2*(a:Int) + 6*(b gs + (shadow gs).length - 4)
    let cap := 18*(23-(q:Int)) + 3*min (3*(l:Int)) (2*(l:Int)+a)
    cost ≤ cap + Five.limit q ∧ cost + (gaps gs).length ≤ cap + pairCost q := by
  have ok := c.ok
  have fr := c.fr
  have len := c.len
  have x := c.eq
  have s := c.hi
  have eq := (labelCounts ok.1 fr true).2
  have p : 0 ≤ HH true gs := by unfold HH;omega
  have lo : (absent true gs).length ≤ 9 := by omega
  have cnt := helpCount ok fr
  have v := minimumContacts ok fr
  have L := Lane.laneEngaged ok.1 fr true
  have A : (engaged true gs (absent true gs)).length ≤ (close gs).length :=
    subLen (((evenND fr).filter _).filter _) fun _ i =>
      List.mem_filter.mpr ⟨(List.mem_filter.mp i).1,decide_eq_true (four i)⟩
  have O := PrivateHelper.available ok.1 fr true
  have P := Five.packing ok.1 fr true
  have R := Dense.holeCount ok.1 fr true
  have J := shadowCount gs
  have nn := (thinFacts gs (helpers true gs)).1
  have u := summed ok.1 fr lo (H:=helpers true gs) (List.Subset.refl _)
  simp only [test,decide_eq_true_eq] at u
  obtain ⟨i,_,j,_⟩ := u
  simp only [Peak.account,stat,gaps,pairCost,b] at *
  constructor <;> omega

theorem capArithmetic {q l d a g : Nat} {z : Int}
    (m : 6 ≤ q) (u : q ≤ 9) (p : l+d = q)
    (v : a ≤ 6) (r : q = 9 → a ≤ 3) (j : 4 ≤ z)
    (k : let cost := 354 + 2*(a:Int) + 6*(z-4)
         let cap := 18*(23-(q:Int)) + 3*min (3*(l:Int)) (2*(l:Int)+a)
         cost ≤ cap + Five.limit q ∧ cost + g ≤ cap + pairCost q) :
    d ≤ 2 ∧ (d = 1 → (g:Int)+6*(z-4) ≤ 21) ∧ (d = 2 → (g:Int)+6*(z-4) ≤ 15) := by
  have h : q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [Five.limit,Five.reserve,pairCost] at k <;> omega

theorem squeeze (c : Top gs) (w : b gs ≤ 2) (lo : 6 ≤ (absent true gs).length) :
    let d := (far gs).length
    let z := b gs + (shadow gs).length
    d ≤ 2 ∧ (d = 1 → ((gaps gs).length:Int)+6*(z-4) ≤ 21) ∧
      (d = 2 → ((gaps gs).length:Int)+6*(z-4) ≤ 15) := by
  have eq := (labelCounts c.ok.1 c.fr true).2
  have p : 0 ≤ HH true gs := by unfold HH;omega
  have s := c.hi
  refine capArithmetic lo (by omega) (partition gs) (saturationCap c.ok.1 c.fr true)
    ?_ (shadowBound c.ok w) (lowerBill c)
  intro high
  have k : ((saturated true gs (absent true gs)).length:Int) ≤ 3 :=
    (Lane.budget c.ok.1 c.fr (c.tight (by omega))).1
  omega

theorem ample (ok : Run true gs) (fr : Fresh gs) (use : NoLeaf true gs)
    (no : HH true gs = 0) : Ample gs := by
  intro h m
  obtain ⟨k,v⟩ := List.mem_filter.mp m
  have e : rCount true gs h = 0 := of_decide_eq_true v
  have := Lane.contactFloor ok fr use no k
  omega

theorem twoPaid (c : Top gs) (lo : 6 ≤ (absent true gs).length) (a : Ample gs) :
    2 ≤ b gs := by
  apply Int.le_of_not_gt;intro w
  obtain ⟨d,i,j⟩ := squeeze c (by omega) lo
  obtain ⟨l,m⟩ := twoLabels c.ok c.fr a (by omega) d
  have k := shadowBound c.ok (by omega)
  have n : 0 < (far gs).length := by
    obtain ⟨e,r,_⟩ := tripleNeeded c.ok (by
      by_cases z : (far gs).length = 2
      · have := j z;omega
      omega)
    exact List.length_pos_of_mem r
  omega

theorem paidOrLinked (c : Top gs) : HH true gs = 0 → 2 ≤ Y gs := by
  intro no
  have eq := (labelCounts c.ok.1 c.fr true).2
  have z : 6 ≤ score true gs := scoreBound c.ok c.fr
  have := twoPaid c (by omega) (ample c.ok c.fr c.use no)
  unfold b at this;omega
end
#print axioms MC.Bridge.paidOrLinked
end MC.Bridge
