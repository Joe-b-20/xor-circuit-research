import LensCheck
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000

def triangle : List Gate :=
  let L := witness.reverse
  let patch : List Gate := [(0x20002000,0x800000),(0x20802000,0x40800040)]
  (L.take 25 ++ patch ++ L.drop 26).reverse

def fork : List Gate :=
  let L := witness.reverse
  let patch : List Gate := [(0x40800040,0x808),(0x408080c0,0x40800848)]
  (L.take 29 ++ patch ++ L.drop 30).reverse

def branch : Gate := (0x40000040,0x800000)
def test (F : List Gate) : Bool :=
  wellFormed F && outputs.all (wires F).contains && decide (wires F).Nodup && tableOK F

theorem sound {F : List Gate} (s : test F) : Valid F ∧ tableOK F := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at s
  exact ⟨⟨⟨s.1.1.1,fun _ m => List.contains_iff_mem.mp
    (List.all_eq_true.mp s.1.1.2 _ m)⟩,Zones.freshWires s.1.2⟩,s.2⟩

theorem triangleResult :
    Valid triangle ∧ triangle.length = 89 ∧ routedCost triangle = 90 ∧ repeats triangle = 1 ∧
      absent triangle = 0 ∧ cost triangle = 88 := by
  have v : test triangle ∧ triangle.length = 89 ∧ numbers triangle = (90,1,0,88) := by native_decide
  obtain ⟨p,t⟩ := sound v.1
  have z := v.2.2
  rw [checked t] at z
  simp only [Prod.mk.injEq] at z
  exact ⟨p,v.2.1,z⟩

theorem forkResult :
    Valid fork ∧ fork.length = 89 ∧ routedCost fork = 91 ∧ repeats fork = 2 ∧ absent fork = 0 ∧
    cost fork = 90 ∧ Pivot fork 6 branch ∧ Bundle.Valid (rerun fork 6 branch) ∧
      Bundle.totalCost (rerun fork 6 branch) = 88 := by
  have v : test fork ∧ fork.length = 89 ∧ numbers fork = (91,2,0,90) ∧
      pivotOK fork 6 branch ∧ discounted fork (neededAt 6 branch) = 88 := by native_decide
  obtain ⟨p,t⟩ := sound v.1
  obtain ⟨_,l,z,q,r⟩ := v
  rw [checked t] at z
  simp only [Prod.mk.injEq] at z
  have k := checkPivot t q
  rw [changed t] at r
  exact ⟨p,l,z.1,z.2.1,z.2.2.1,z.2.2.2,k,validRerun p k,r⟩

theorem growthResult :
    Valid Zones.growth ∧ Zones.growth.length = 91 ∧ routedCost Zones.growth = 95 ∧
    repeats Zones.growth = 4 ∧ absent Zones.growth = 0 ∧ cost Zones.growth = 93 := by
  have v : test Zones.growth ∧ Zones.growth.length = 91 ∧ numbers Zones.growth = (95,4,0,93) :=
    by native_decide
  obtain ⟨p,t⟩ := sound v.1
  have z := v.2.2
  rw [checked t] at z
  simp only [Prod.mk.injEq] at z
  exact ⟨p,v.2.1,z⟩

theorem sharp90 :
    (∀ F, Valid F → 0 < repeats F → 90 ≤ routedCost F) ∧
    (∃ F, Valid F ∧ 0 < repeats F ∧ routedCost F = 90) := by
  obtain ⟨v,_,c,r,_⟩ := triangleResult
  exact ⟨fun _ => ninety,triangle,v,by omega,c⟩

theorem optimalPlan :
    (∀ P, Bundle.Valid P → 88 ≤ Bundle.totalCost P) ∧
    (∃ P, Bundle.Valid P ∧ Bundle.totalCost P = 88) := by
  obtain ⟨_,_,_,_,_,_,_,a,b⟩ := forkResult
  exact ⟨fun _ => Bundle.cost88,_,a,b⟩

theorem sharpProjection :
    (∀ F, Valid F → 88 ≤ cost F) ∧ Valid witness ∧ cost witness = 88 := by
  have a := shorter witness
  have b := countWitness.1
  have c := projected88 validWitness
  exact ⟨fun _ => projected88,validWitness,by omega⟩

#print axioms sharp90
#print axioms optimalPlan
#print axioms sharpProjection
#print axioms growthResult
end MC.Cut.Strip.Lens
