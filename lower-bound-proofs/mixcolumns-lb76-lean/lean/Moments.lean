import Shapes
import SevenPacking
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def extraR (r : Nat) : Int := ↑(r-1)
def dark (r u : Nat) : Int := if r = 0 then (u : Int)-1 else 0
def weightedU (r u : Nat) := extraR r * (u : Int)
def plain (r u : Nat) := weightedU r u - dark r u
def joint (r u : Nat) := 2*weightedU r u - 3*dark r u
def bonusU (r u : Nat) : Int := if r = 3 then ↑u else 0
def pairCost (u : Nat) : Int := ↑(u*(u-1))

/-- The three local inequalities require at most 4 times 9 cases. -/
theorem localBills : ∀ r ∈ List.range 4, ∀ u ∈ List.range 9,
    let b : Int := ↑(r+u)
    6*b ≤ 18 + pairCost u + 2*bonusU r u + 2*plain r u ∧
    8*b ≤ 20 + 2*pairCost u + 2*bonusU r u + 2*extraR r + plain r u + joint r u ∧
    (u ≤ 7 → 10*b ≤ 30 + pairCost u + 2*bonusU r u + 2*plain r u + joint r u + weight7 u) := by
  decide +kernel

noncomputable section
variable {t : Bool} {gs F T : List Gate} {e a : Int}

def rCount (t : Bool) (gs : List Gate) (h : Mask) := (repLinks t gs h).length
def uCount (t : Bool) (gs : List Gate) (h : Mask) := (missLinks t gs h).length
def total (t : Bool) (gs : List Gate) (H : Word) (f : Nat → Nat → Int) :=
  (H.map fun h => f (rCount t gs h) (uCount t gs h)).sum
def stat (t : Bool) (gs : List Gate) := total t gs (helpers t gs)
def repeatRank (t : Bool) (gs : List Gate) := stat t gs (fun r _ => extraR r)
def incidenceRank (t : Bool) (gs : List Gate) := stat t gs plain
def coupledRank (t : Bool) (gs : List Gate) := stat t gs joint

theorem total_cons (t : Bool) (gs : List Gate) (H : Word) (h : Mask) (f : Nat → Nat → Int) :
    total t gs (h::H) f = f (rCount t gs h) (uCount t gs h) + total t gs H f := by
  simp [total]

theorem totalBills (wf : wellFormed gs) (fr : Fresh gs)
    (low : (absent t gs).length ≤ 8) {H : Word} (s : H ⊆ helpers t gs) :
    let n : Int := (allContacts t gs H).length
    let b : Int := (fullLabels t gs H).length
    let p : Int := (usedPairs t gs H).length
    let d := total t gs H (fun r _ => extraR r)
    let i := total t gs H plain
    let j := total t gs H joint
    let h : Int := H.length
    6*n ≤ 18*h+p+2*b+2*i ∧
    8*n ≤ 20*h+2*p+2*b+2*d+i+j ∧
    ((absent t gs).length = 7 → 10*n ≤ 30*h+p+2*b+2*i+j+(H.map (w7 t gs)).sum) := by
  induction H with
  | nil => simp [total,allContacts,fullLabels,usedPairs]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp s
    have l : uCount t gs h ≤ (absent t gs).length := List.length_filter_le _ _
    have r : rCount t gs h ≤ 3 := (repLimit wf fr m).1
    obtain ⟨a,b,c⟩ := localBills (rCount t gs h) (List.mem_range.mpr (by omega))
      (uCount t gs h) (List.mem_range.mpr (by omega))
    have y : ((fullUse t gs h).length : Int) = bonusU (rCount t gs h) (uCount t gs h) := by
      simp only [bonusU,fullUse,rCount,uCount];split <;> simp
    obtain ⟨i,j,k⟩ := ih s
    have v : w7 t gs h = weight7 (uCount t gs h) := rfl
    simp only [total_cons,allContacts,fullLabels,usedPairs,List.flatMap_cons,List.length_append,
        List.length_map,orderSize,List.length_cons,List.map_cons,List.sum_cons,Int.natCast_add,
        Int.natCast_one] at i j k ⊢
    simp only [rCount,uCount] at *
    unfold pairCost at a b c
    refine ⟨by omega,by omega,?_⟩
    intro eq
    have z := k eq
    have z' := c (by omega)
    omega

theorem rankPrices (ok : Run t gs) (fr : Fresh gs) (low : (absent t gs).length ≤ 8) :
    let q : Int := (absent t gs).length
    let p := pairCost (absent t gs).length
    let h : Int := (helpers t gs).length
    let b := Y gs + HH t gs
    let d := repeatRank t gs
    let i := incidenceRank t gs
    let j := coupledRank t gs
    6*(32+h+q-b) ≤ 18*h+p+2*q+2*i ∧
    8*(32+h+q-b) ≤ 20*h+2*p+2*q+2*d+i+j ∧
    (q = 7 → 10*(32+h+q-b) ≤ 30*h+p+2*q+2*i+j+28) := by
  obtain ⟨a,b⟩ := packLabels ok.1 fr t
  have l := minimumContacts ok fr
  obtain ⟨c,d,e⟩ := totalBills ok.1 fr low (H:=helpers t gs) (fun _ m => m)
  dsimp only [repeatRank,incidenceRank,coupledRank,stat,pairCost]
  refine ⟨by omega,by omega,?_⟩
  intro q
  have k : (absent t gs).length = 7 := by omega
  have := packingSeven ok.1 fr k
  have := e k
  omega

theorem noAbsent (ok : Run t gs) (fr : Fresh gs) (zero : (absent t gs).length = 0) :
    3*(32 - Y gs - HH t gs - ((helpers t gs).length : Int)) ≤ X gs + Y gs := by
  let B := (helpers t gs).filter fun h => rCount t gs h == 3
  have n : B.Nodup := (ndOdd fr).filter _ |>.filter _
  have f : ∀ h ∈ B, Full gs (core t) h := by
    intro h m
    obtain ⟨i,j⟩ := List.mem_filter.mp m
    exact (repLimit ok.1 fr i).2 (beq_iff_eq.mp j)
  have a := three_per_full (ps:=evens gs) ok.1 fr n f (by
    rintro x ⟨b,mb,c,mc,eq,g,m,p⟩
    apply evenMem t (allWires ok.1 m (p.mem_iff.mpr (by simp)))
    rw [eq,odd_additive _ _,boundary_odd t _ mb,boundary_odd t _ mc];rfl)
  have bound (H : Word) (s : H ⊆ helpers t gs) :
      (allContacts t gs H).length ≤ 2*H.length + (H.filter fun h => rCount t gs h == 3).length := by
    induction H with
    | nil => simp [allContacts]
    | cons h H ih =>
      obtain ⟨m,s⟩ := List.cons_subset.mp s
      have l := (repLimit ok.1 fr m).1
      have u : (missLinks t gs h).length ≤ (absent t gs).length := List.length_filter_le _ _
      specialize ih s
      simp only [allContacts,List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,List.filter_cons,rCount,beq_iff_eq] at ih ⊢
      split <;> (try simp only [List.length_cons]) <;> omega
  have v : (allContacts t gs (helpers t gs)).length ≤ 2*(helpers t gs).length + B.length :=
    bound _ (fun _ m => m)
  have l := minimumContacts ok fr
  have := (evenSize gs t).1
  omega
end
end MC.Reverse
