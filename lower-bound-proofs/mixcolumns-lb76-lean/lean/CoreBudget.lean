import CoreSpokes
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 6400000
noncomputable section
open Classical
variable {gs : List Gate} {h i : Mask}

def loss (gs : List Gate) := stat true gs thin
def shortfall (gs : List Gate) (h : Mask) : Int := ((2-uCount true gs h : Nat) : Int)

theorem lossEq (gs : List Gate) :
    loss gs = ((shadow gs).map (shortfall gs)).sum := by
  unfold loss stat shadow
  induction helpers true gs with
  | nil => rfl
  | cons h H ih =>
    rw [total_cons,List.filter_cons,ih]
    simp only [decide_eq_true_eq,thin]
    split <;> simp [shortfall]

theorem fee (m : h ∈ shadow gs) : shortfall gs h ≤ loss gs := by
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have u := (thinFacts gs (helpers true gs)).2.2 _ a
  simpa only [thin,of_decide_eq_true b,if_true] using u

theorem pos (m : h ∈ shadow gs) (l : loss gs ≤ 1) : 1 ≤ uCount true gs h := by
  have := fee m
  unfold shortfall at this;omega

theorem pos2 (m : h ∈ shadow gs) (l : loss gs = 0) : 2 ≤ uCount true gs h := by
  have := fee m
  unfold shortfall at this;omega

theorem closeEq (s : Stage gs) : close gs = absent true gs :=
  List.filter_eq_self.mpr (fun x m => decide_eq_true (atShort s.p x m))

theorem zeroCost (s : Stage gs) :
    let q : Int := (absent true gs).length
    4*(55-2*b gs)+5*loss gs+(gaps gs).length ≤ 10*(23-q-b gs) +
    2*stat true gs isFull + 2*stat true gs weightedU + pairCost (absent true gs).length := by
  have ok := s.c.ok
  have fr := s.c.fr
  have n := minimumContacts ok fr
  have E := (labelCounts ok.1 fr true).2
  have h := helpCount ok fr
  have len := s.c.len
  have x := s.c.eq
  have hi := (ledger s.c s.l).hi
  have v := Peak.summed ok.1 fr hi (H:=helpers true gs) (List.Subset.refl _)
  simp only [test,decide_eq_true_eq] at v
  have a := v.2.2.2.2.1 (Or.inl (by rw [closeEq s];omega))
  have t := occupied ok.1 fr (show (close gs).Nodup from (aND fr).filter _)
  clear v
  simp only [Peak.account,loss,stat,gaps,closeEq s,pairCost,b] at *
  omega

structure Bounds (q j g : Nat) (t : Int) : Prop where
  low : q ≤ 6
  helpers : j ≤ 2
  one : 1 ≤ j → 3 ≤ q → 4*q ≤ g+6 → t ≤ 1 ∧ (g:Int)+2+2*t < 4*(q:Int)
  two : 2 ≤ j → 2 ≤ q → 2*q ≤ g+2 →
    t ≤ 1 ∧ g+6 < 4*q ∧ g < 16 ∧ (1 ≤ t → g < 10)
  few : 2 ≤ j → 1 ≤ q → t < 4

theorem numeric {q j m a g : Nat} {b t F Z : Int} (k : Ledger q j m a g b t F Z)
    (hi : q ≤ 6) (lo : 6 ≤ (q:Int)+b) (r : q = 6 → a ≤ 3)
    (low : a ≥ 4 → 6 ≤ g) (med : a ≥ 5 → 12 ≤ g)
    (zero : q = 0 → t = 2*(j:Int)) (x : t = 0 → 12 ≤ g) (y : t ≤ 1 → 6 ≤ g)
    (sp : 4*(55-2*b)+5*t+g ≤ 10*(23-(q:Int)-b)+2*F+2*Z+pairCost q) :
    Bounds q j g t := by
  obtain ⟨_,lb,aa,_,nt,cap,eq,one,two,sh,size,four,six,twenty⟩ := k
  have d : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pairCost, eq_self, true_implies] at * <;> constructor <;> intros <;> omega

theorem bounds (s : Stage gs) :
    Bounds (absent true gs).length (shadow gs).length (gaps gs).length (loss gs) := by
  have lo := hhThree s
  have up := s.c.hi
  have low : 6 ≤ score true gs := scoreBound s.c.ok s.c.fr
  have eq := (labelCounts s.c.ok.1 s.c.fr true).2
  have nz := (Y_range gs).1
  have pay (m : Nat) (v : m ≤ (Lane.loaded true gs).length) :
      (m-1)*(m-2) ≤ (gaps gs).length := by
    have w := loadedCost s.c.ok.1 s.c.fr
    rw [closeEq s] at w
    exact Nat.le_trans (Nat.mul_le_mul (Nat.sub_le_sub_right v 1) (Nat.sub_le_sub_right v 2)) w
  refine numeric (ledger s.c s.l) (by omega) (by unfold b;omega) ?_ (pay 4) (pay 5)
    ?_ (fun t => gapRank s.c.ok s.c.fr 2 (by decide) s.p (fun _ i => pos2 i t))
    (fun t => gapRank s.c.ok s.c.fr 1 (by decide) s.p (fun _ i => pos i t)) (zeroCost s)
  · intro h
    have v : ((Lane.loaded true gs).length:Int) ≤ 3 :=
      (Lane.budget s.c.ok.1 s.c.fr (s.c.tight (by omega))).1
    omega
  intro q
  have w (h : Mask) : shortfall gs h = 2 := by
    have : uCount true gs h ≤ (absent true gs).length := List.length_filter_le _ _
    unfold shortfall;omega
  rw [lossEq]
  induction shadow gs with
  | nil => simp
  | cons h H ih => rw [List.map_cons,List.sum_cons,List.length_cons,w,ih];omega
end
#print axioms MC.Island.bounds
end MC.Island
