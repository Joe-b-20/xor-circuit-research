import TrailRows
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask} {H : List Gate}
theorem repeatedResidue (q : Exact F T r) (m : h ∈ Routes.shared F) :
    ∃ i ∈ positions, block i = r ∧ rest i (val h) = T := by
  obtain ⟨l,e⟩ := sharedMem.mp m
  obtain ⟨i,j,v⟩ := orient q l e
  obtain ⟨t,w⟩ := bitOf q.nz
  exact ⟨i,(List.mem_filter.mp v.2.2.1).1,regionMark q (v.outside w),v.2.2.2.2.2.1⟩

theorem sameOutput (q : Exact F T r) (m : h ∈ Routes.shared F) (n : g ∈ Routes.shared F)
    (a : val h ∈ outputs) (b : val g ∈ outputs) : h = g := by
  obtain ⟨i,s,u,y⟩ := repeatedResidue q m
  obtain ⟨j,t,v,z⟩ := repeatedResidue q n
  obtain ⟨k,o,l⟩ := someLane q.nz
  have single := laneOf o ((stageInfo q.valid.fr).2.2.1 _ q.base _ o l)
  apply sameGate q.valid.fr (sharedMem.mp n).1 (sharedMem.mp m).1
  exact targetTable _ s _ t (u.trans v.symm) _ a _ b (by rw [y];exact q.nz)
    (by rw [y];exact single) (y.trans z.symm)

def targets (F : List Gate) := (Routes.shared F).filter (fun h => outputs.contains (val h))
def hidden (F : List Gate) := (Routes.shared F).filter (fun h => !outputs.contains (val h))

theorem atMostOne (q : Exact F T r) : (targets F).length ≤ 1 := by
  have y : (targets F).Nodup := ((gatesND q.valid.fr).filter _).filter _
  by_cases z : targets F = []
  · simp [z]
  obtain ⟨g,l⟩ := List.exists_mem_of_ne_nil _ z
  obtain ⟨s,u⟩ := List.mem_filter.mp l
  apply subLen y (ys:=[g])
  intro h a
  obtain ⟨m,n⟩ := List.mem_filter.mp a
  exact List.mem_singleton.mpr (sameOutput q m s (List.contains_iff_mem.mp n) (List.contains_iff_mem.mp u))

theorem manyHidden (q : Exact F T r) : repeats F ≤ (hidden F).length + 1 := by
  have y : (Routes.shared F).length = (hidden F).length + (targets F).length := by
    unfold hidden targets;generalize Routes.shared F = L
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.filter_cons,List.length_cons]
      cases outputs.contains (val x) <;> simp at ih ⊢ <;> omega
  have := q.number;have := atMostOne q;omega

def Dedicated (F : List Gate) (T : Mask) (h k : Gate) :=
  k ∈ F ∧ weightAt F k = 1 ∧ Child h k ∧ (∃ j ∈ usesAt F k, seeAt j T = T) ∧
    ∀ g ∈ F, 1 < weightAt F g → Child g k → g = h

def DistinctUses (F : List Gate) (T : Mask) (d : Spot) :=
  ∃ L : List Gate, L.Nodup ∧ repeats F ≤ L.length + 1 ∧
    ∀ k ∈ L, k ≠ d.2 ∧ ∃ h ∈ hidden F, Dedicated F T h k

theorem realUses (q : Exact F T r) (z : ExitAt F r T d) : DistinctUses F T d := by
  obtain ⟨f,_,_,b⟩ := owners q z
  have n : (hidden F).Nodup := ((gatesND q.valid.fr).filter _).filter _
  refine ⟨(hidden F).map f,injMapND n ?_,by rw [List.length_map];exact manyHidden q,?_⟩
  · intro x m y u l
    have m1 := (List.mem_filter.mp m).1;have u1 := (List.mem_filter.mp u).1
    exact ownerUnique m1 u1 (b _ m1).1 (by rw [l];exact (b _ u1).1)
  intro k m
  obtain ⟨h,y,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,w⟩ := List.mem_filter.mp y
  have e := b _ a
  refine ⟨e.2.2.1,h,y,?_⟩
  rcases e.1 with ⟨_,j,s,t⟩|v
  · have c := List.contains_iff_mem.mpr ((Zones.zoneSeeds _ s).2.2 t)
    rw [c] at w;contradiction
  exact v
#print axioms realUses

end
end MC.Cut.Strip.Trail
