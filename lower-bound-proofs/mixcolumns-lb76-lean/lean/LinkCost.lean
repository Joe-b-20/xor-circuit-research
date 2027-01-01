import Independent
import LaneFrontier
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def accepts (t : Bool) (s x y : Int) (q a : Nat) :=
  let h := 43-x-y
  let k := y+s-q-needBits t
  let n := 32+h+q-(y+s-q)
  let f := min ((x+y-q)/3) (limitF t-2*a)
  let pairs := pairCost q-pairCost a
  let z : Int := 2*q+a
  decide (4*n ≤ 10*h+2*f+min (pairs+2*z) (min pairs (Five.limit q)+2*(z+k)))

def options (t : Bool) (s x y : Int) (q : Nat) :=
  (List.range (min q (limitS t).toNat + 1)).filter (accepts t s x y q)

variable {t : Bool} {gs : List Gate}

theorem jointPrice (ok : Run t gs) (fr : Fresh gs) :
    let q : Int := (absent t gs).length
    let a : Int := (loaded t gs).length
    stat t gs weightedU ≤ 2*q+a ∧
    stat t gs plain ≤ 2*q+a+Y gs+HH t gs-needBits t := by
  have a := globalColors ok fr
  have v := (laneEngaged ok.1 fr t).2
  have g := splitStat t gs
  have k : (engaged t gs (absent t gs)).length ≤ (absent t gs).length := List.length_filter_le _ _
  dsimp only at v ⊢
  unfold incidenceRank at g
  unfold loaded
  unfold stat at *
  cases t <;> simp only [wide,if_true,Bool.false_eq_true,if_false] at v <;> omega

theorem master (wf : wellFormed gs) (fr : Fresh gs) (low : (absent t gs).length ≤ 12) :
    let n : Int := (allContacts t gs (helpers t gs)).length
    let h : Int := (helpers t gs).length
    let p : Int := (usedPairs t gs (helpers t gs)).length
    let f := stat t gs isFull
    4*n ≤ 10*h+2*f+p+2*stat t gs weightedU ∧
    4*n ≤ 10*h+2*f+p+2*stat t gs plain ∧
    4*n ≤ 10*h+2*f+Five.limit (absent t gs).length+2*stat t gs plain := by
  have r := Reverse.ledgerRates wf fr low (H:=helpers t gs) (List.Subset.refl _)
  have a := PrivateHelper.ledgerRates wf fr low (H:=helpers t gs) (List.Subset.refl _)
  have y := Five.packing wf fr t
  simp only [Reverse.rates,PrivateHelper.rates,decide_eq_true_eq] at r a
  have i := r.1
  have z := r.2.2.2.2.2.1
  have b := a.2.2.2.1
  clear r a
  simp only [PrivateHelper.book,ledger,stat] at i z b ⊢
  omega

theorem charge (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 75)
    (r : overflowAt t gs ≤ 1) (low : (absent t gs).length ≤ 12) :
    (loaded t gs).length ∈ options t (score t gs) (X gs) (Y gs) (absent t gs).length := by
  have a := budget ok.1 fr r
  have u := master ok.1 fr low
  have x := jointPrice ok fr
  have d := missingPairs ok.1 fr r
  have q := helpCount ok fr
  have k := labelCounts ok.1 fr t
  have g := minimumContacts ok fr
  have f := fullBudget ok.1 fr t
  have sub : (loaded t gs).length ≤ (absent t gs).length := List.length_filter_le _ _
  change ((loaded t gs).length : Int) ≤ limitS t ∧ stat t gs isFull +
    2*((loaded t gs).length : Int) ≤ limitF t at a
  dsimp only at u x
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩
  unfold accepts
  apply decide_eq_true
  omega

end MC.Lane
