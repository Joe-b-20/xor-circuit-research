import HoleCount
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 3200000
noncomputable section
variable {t : Bool} {gs : List Gate} {H : Word}

theorem identity (wf : wellFormed gs) (fr : Fresh gs)
    (sub : H ⊆ helpers t gs) (good : ∀ h ∈ H, 3 ≤ degree t gs h ∧ degree t gs h ≤ 5) :
    4*((allContacts t gs H).length : Int) + 2*(five t gs H).length =
      10*(H.length : Int) + 2*total t gs H isFull + 2*total t gs H plain +
        (usedPairs t gs H).length := by
  have one : ∀ r ∈ List.range 4, ∀ u ∈ List.range 6, 3 ≤ r+u → r+u ≤ 5 →
      4*((r+u : Nat) : Int) + (if r+u = 5 then 2 else 0) =
        10 + 2*isFull r u + 2*plain r u + pairCost u := by decide +kernel
  induction H with
  | nil => simp [five,allContacts,usedPairs,total]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    have r : rCount t gs h ≤ 3 := (repLimit wf fr m).1
    specialize ih s (fun _ j => good _ (List.mem_cons_of_mem _ j))
    obtain ⟨a,b⟩ := good h List.mem_cons_self
    unfold degree at a b
    have k := one _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) a b
    simp only [List.length_cons,allContacts,usedPairs,List.flatMap_cons,List.length_append,
      List.length_map,orderSize,five,List.filter_cons,beq_iff_eq,degree,total_cons,
      pairCost,rCount,uCount] at k ih ⊢
    split <;> (try rw [List.length_cons]) <;> omega

def edges (t : Bool) (gs : List Gate) := (usedPairs t gs (helpers t gs)).length
def vacancies (t : Bool) (gs : List Gate) := (holes t gs (absent t gs)).length
def big (t : Bool) (gs : List Gate) := (five t gs (helpers t gs)).length
def small (t : Bool) (gs : List Gate) := howMany t gs (helpers t gs) 3
def busy (t : Bool) (gs : List Gate) := (engaged t gs (absent t gs)).length

theorem cost (ok : Run t gs) (fr : Fresh gs) (b : Branch t gs) (s : Strict t gs) :
    let M : Int := if t then 36 else 48
    let B : Int := if t then 8 else 6
    let q : Int := (absent t gs).length
    let K : Int := (bills t gs).length
    let f := stat t gs isFull
    let a : Int := (loaded t gs).length
    let Z := stat t gs weightedU
    let R := stat t gs dark
    let A : Int := busy t gs
    let P : Int := edges t gs
    let D : Int := big t gs
    0 ≤ slack t gs ∧
    2*slack t gs + 2*D + (M-P) ≤ 2*(f+a-B) ∧
    2*slack t gs + (vacancies t gs : Int) ≤ 2*(q-4) + 4 ∧
    (small t gs : Int) + 2*Y gs ≤ (if t then 3 else 2) + D ∧
    Z ≤ 2*A + a ∧ K ≤ wide t * (q-A) ∧
    2*(B+2*q + Y gs + R) + 2*D + (M-P) ≤ 2*(Z+f+(needBits t : Int)) := by
  have a := identity ok.1 fr (List.Subset.refl _) s.1
  have m := minimumContacts ok fr
  have h := (histogram s.1).2
  have g := globalColors ok fr
  have w := laneEngaged ok.1 fr t
  have l := (splitStat t gs).1
  unfold incidenceRank at l
  have v := holeCount ok.1 fr t
  have z : (engaged t gs (absent t gs)).length ≤ (absent t gs).length := List.length_filter_le _ _
  obtain ⟨_,q,_,_,_,_⟩ := b
  rw [q] at v
  simp only [Strict] at s
  dsimp only [busy,slack,vacancies,edges,big,small,bills,stat,loaded] at *
  cases t <;> simp only [wide,needBits,Bool.false_eq_true,if_true,if_false] at * <;> omega

theorem allowance (ok : Run t gs) (fr : Fresh gs) (b : Branch t gs) (s : Strict t gs) :
    0 ≤ slack t gs ∧ slack t gs ≤ 2 ∧
    2*slack t gs + (vacancies t gs : Int) ≤ 2*((absent t gs).length : Int)-4 := by
  have c := cost ok fr b s
  simp only [Strict,edges] at c s
  omega
end
end MC.Dense
