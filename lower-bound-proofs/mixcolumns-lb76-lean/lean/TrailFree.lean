import TrailNeed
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

def model (F H : List Gate) := Flow.build F H seeAt

theorem promoted (p : Valid F) (y : Pool F seeAt H) : WithBase F H whole seeAt := by
  have q := Flow.ordinary p whole
  refine ⟨?_,q.finish,q.handoff,?_⟩
  · intro i s a x m
    exact List.mem_cons.mpr ((List.mem_cons.mp (q.start i s a x m)).imp_right (fun z => y.cover z))
  intro g w i v a n b z
  exact q.equation _ w _ v a n (fun t => b (y.cover t)) z

theorem modelCost (q : Exact F T r) (y : Pool F seeAt H) : Bundle.totalCost (model F H) ≤ 88 := by
  have a := y.cost
  have b := q.allPaid
  rw [Lens.bill F (tax F H seeAt)] at b
  have s : Bundle.size (model F H) = rates F (tax F H seeAt) := by
    funext i;simp [Bundle.size,model,Flow.build,rates,runInk]
  rw [Bundle.totalCost,s]
  change kept H + _ ≤ _
  unfold rates;omega

theorem modelStock (p : Valid F) (y : Pool F seeAt H) (s : i ∈ positions)
    (m : g ∈ F) (u : i ∈ usesAt F g) : seeAt i (val g) ∈ Bundle.stock (model F H) i := by
  have l := promoted p y
  exact (Flow.run p l s (Flow.ready p l s) (List.Subset.refl _) p.ok.1).2 _
    (tailVal (List.mem_map_of_mem m)) (used u)

theorem projNZ (q : Exact F T r) (v : Oriented F T g i j) : seeAt i (val g) ≠ 0 := by
  intro e
  have a := v.2.2.2.2.2.1
  have y : val g = T := by simpa [Flow.rest,e] using a
  exact Lens.offStage v.2.1 (y.symm ▸ q.base)

theorem notPure (q : Exact F T r) (v : Oriented F T g i j) (y : Fresh H) :
    val g ∉ stage H := by
  intro m
  have u := Lens.intact (List.mem_filter.mp v.2.2.1).1 ((stageInfo y).2.2.1 _ m) (projNZ q v)
  have l := v.2.2.2.2.2.1
  exact q.nz (by rw [←l,Flow.rest,u];simp)


end
end MC.Cut.Strip.Trail
