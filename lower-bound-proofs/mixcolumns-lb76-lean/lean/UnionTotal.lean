import UnionSites
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word}

def positions := List.range 8
def tallyAt (T : List Gate) (i : Nat) :=
  2*(project i).erased T + ((project i).mixed T - 8)
def additiveCost (T : List Gate) := (positions.map (tallyAt T)).sum
def hits (I : List Nat) (z : Mask) :=
  (I.filter (fun i => (project i).lit z)).length
def beyond (z : Mask) := hits positions z - 1
def sharedCost (U : Word) := (U.map beyond).sum

private theorem flipCount (U : Word) (I : List Nat) :
    (I.map fun i => (U.filter (project i).lit).length).sum = (U.map (hits I)).sum := by
  induction I with
  | nil => induction U <;> simp_all [hits]
  | cons i I ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction U with
    | nil => rfl
    | cons x U ih =>
      simp only [List.filter_cons,List.map_cons,List.sum_cons]
      have z : hits (i::I) x = hits I x + if (project i).lit x then 1 else 0 := by
        unfold hits;rw [List.filter_cons];split <;> rfl
      rw [z];split <;> (try simp only [List.length_cons]) <;> omega

private theorem sumPrices (p : Duality t F T U) (I : List Nat) (s : ∀ i ∈ I, i < 8) :
    (I.map fun i => (U.filter (project i).lit).length).sum =
      (I.map (floorAt t)).sum + (I.map (tallyAt T)).sum := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have r := (stripePrice p (s i List.mem_cons_self)).2
    rw [p.bill] at r
    have v := ih (fun j l => s j (List.mem_cons_of_mem _ l))
    simp only [List.map_cons,List.sum_cons]
    unfold tallyAt at *
    omega

theorem totalFloor (t : Bool) : (positions.map (floorAt t)).sum = 108 := by
  cases t <;> native_decide

theorem total (p : Duality t F T U) :
    (U.map (hits positions)).sum = 108 + additiveCost T := by
  rw [← flipCount,sumPrices p positions (fun _ m => List.mem_range.mp m),totalFloor]
  rfl

private theorem plus (U : Word) :
    (U.map (hits positions)).sum ≤ U.length + sharedCost U := by
  unfold sharedCost beyond
  induction U with
  | nil => simp
  | cons x U ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons];omega

/-- Every occurrence after the first at a different bit position
allows one unit of sharing. Cancellations and duplicate mixes raise
the amount of required sharing, even when there are no contacts. -/
theorem demand (p : Duality t F T U) :
    108 + additiveCost T ≤ F.length + sharedCost U := by
  have r := plus U
  rw [total p] at r
  have n : U.length = F.length := by
    obtain ⟨tag,i,_⟩ := realize p.ok p.fr p.recd
    rw [i,List.length_map]
  rw [n] at r;exact r

theorem required (p : Duality t F T U) :
    (F.length ≤ 87 → 21 + additiveCost T ≤ sharedCost U) ∧
    (F.length ≤ 76 → 32 + additiveCost T ≤ sharedCost U) := by
  have := demand p;omega
#print axioms MC.Footprint.demand
#print axioms MC.Footprint.required
end MC.Footprint
