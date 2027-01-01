import ArmGeometry
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 250000
set_option maxRecDepth 6400
variable {F T : List Gate} {t : Bool} {U : Word} {e a : Int} {i : Nat}

private theorem countMap (t : Bool) (i n : Nat) (f : Mask → Nat) (m : Mask → Nat) (H : Word)
    (w : ∀ h ∈ H, price t i n (f h) ≤ m h) :
    n*(H.filter fun h => f h == i).length + 3*(H.filter fun h => f h == nextSite t i).length ≤
      (H.map m).sum := by
  induction H with
  | nil => simp
  | cons h H ih =>
    have s := w h (by simp)
    have q := ih (fun x a => w x (List.mem_cons_of_mem _ a))
    simp only [List.filter_cons,beq_iff_eq,List.map_cons,List.sum_cons]
    unfold price at s
    split <;> split <;> rename_i a b <;>
      (first | rw [if_pos a] at s | rw [if_neg a] at s) <;>
      (first | rw [if_pos b] at s | rw [if_neg b] at s) <;>
      (try simp only [List.length_cons,Nat.mul_succ]) <;> omega

theorem tally (p : Duality t F T U) (i n : Nat) (B : Word)
    (v : ∀ r ∈ fullRows (core t), price t i n (place t r.2) ≤ uses B r.2) :
    n*pop t F i + 3*pop t F (nextSite t i) ≤ cost t (rich t F) B := by
  apply countMap t i n (site t) (fun h => uses B (bucket t h)) (rich t F)
  intro h hm
  have r := Lane.active hm
  have u := v (h,bucket t h) (fullSpec ((repLimit p.ok.1 p.fr r.1).2 r.2)).1
  exact u

theorem inputBudget (p : Duality t F T U) (hi : i < 8) :
    2*pop t F i + 3*pop t F (nextSite t i) ≤ 8 + overflowAt t F := by
  have m := List.mem_range.mpr hi
  obtain ⟨d,l,s,_⟩ := valid i m
  have r := capacity p d (s t)
  rw [l] at r
  exact Nat.le_trans (tally p i 2 (four i) (fun a b => (geometry t a b i m).1)) r

theorem matchedBudget (s : Stable F T e a) (hi : i < 8) :
    6*(pop false F i + pop true T i) + 3*(pop false F (nextSite false i) +
      pop true T (nextSite true i)) ≤ 24 + (overflowAt false F + overflowAt true T) := by
  have m := List.mem_range.mpr hi
  obtain ⟨_,_,_,d,l,u⟩ := valid i m
  have z := jointCapacity s d u
  rw [l] at z
  obtain ⟨_,_,p,q⟩ := paired s
  have b := tally p i 6 (lane false i) (fun a b => Nat.le_of_eq (geometry false a b i m).2)
  have c := tally q i 6 (lane true i) (fun a b => Nat.le_of_eq (geometry true a b i m).2)
  simp only [lane,Bool.false_eq_true,if_false,if_true] at b c
  omega
#print axioms MC.Demand.geometry
#print axioms MC.Demand.matchedBudget
end MC.Demand
