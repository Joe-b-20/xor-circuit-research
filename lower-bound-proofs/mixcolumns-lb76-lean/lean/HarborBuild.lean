import PortalsBoundary
namespace MC.Cut.Strip.Harbor
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}

/-- A plan in progress. No condition on its output masks yet. -/
structure Build (F : List Gate) (P : Bundle.Plan) : Prop where
  wf : wellFormed P.root
  fr : Fresh P.root
  core : wires P.root = stage P.root
  cover : stage F ⊆ stage P.root
  ready : ∀ i ∈ positions, containsAll (Bundle.supply P i) (P.run i)

def top (P : Bundle.Plan) := 0 :: stage P.root

structure Extends (P Q : Bundle.Plan) : Prop where
  base : top P ⊆ top Q
  store : ∀ i, Bundle.stock P i ⊆ Bundle.stock Q i

theorem stays (P : Bundle.Plan) : Extends P P :=
  ⟨List.Subset.refl _,fun _ => List.Subset.refl _⟩

theorem extSupply (l : stage P.root ⊆ stage Q.root)
    (w : ∀ i, (P.run i).map val ⊆ (Q.run i).map val) (j : Nat) :
    Bundle.supply P j ⊆ Bundle.supply Q j := by
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  apply List.mem_cons_of_mem
  refine List.mem_append.mpr ((List.mem_append.mp m).imp (fun h => l h) ?_)
  rw [Bundle.carry,Bundle.carry];split
  · exact fun y => List.mem_filter.mpr ⟨List.mem_append.mpr
      ((List.mem_append.mp (List.mem_filter.mp y).1).imp (fun h => w _ h) (fun h => l h)),
        (List.mem_filter.mp y).2⟩
  exact id

theorem bigger (l : stage P.root ⊆ stage Q.root)
    (w : ∀ i, (P.run i).map val ⊆ (Q.run i).map val) : Extends P Q :=
  ⟨fun _ m => List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (fun m => l m)),
    fun i _ m => List.mem_append.mpr ((List.mem_append.mp m).imp
      (fun h => w i h) (fun h => extSupply l w i h))⟩

theorem here (P : Bundle.Plan) (i : Nat) : top P ⊆ Bundle.stock P i :=
  fun _ m => List.mem_append_right _ (starters _ _ m)

theorem beginBuild (p : Valid F) : ∃ P, Build F P ∧ Bundle.totalCost P ≤ kept F := by
  obtain ⟨H,w,f,h,y,c⟩ := Flow.initial p
  exact ⟨⟨H,fun _ => []⟩,⟨w,f,h,by change stage F ⊆ stage H;rw [y];exact List.Subset.refl _,
    fun _ _ => True.intro⟩,by simpa [Bundle.totalCost,Bundle.size,positions,List.range_succ] using c⟩

theorem Build.extendBase (b : Build F P) (u : x ∈ top P) (v : y ∈ top P)
    (a : singleLane (x ^^^ y)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ x ^^^ y ∈ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 1 := by
  rcases List.mem_cons.mp u with rfl|u
  · exact ⟨P,b,stays _,by simpa using v,by omega⟩
  rcases List.mem_cons.mp v with rfl|v
  · exact ⟨P,b,stays _,by simpa [top] using List.mem_cons_of_mem 0 u,by omega⟩
  by_cases z : x ^^^ y ∈ stage P.root
  · exact ⟨P,b,stays _,List.mem_cons_of_mem _ z,by omega⟩
  let Q : Bundle.Plan := ⟨(x,y)::P.root,P.run⟩
  have k : keepGate (stage P.root) (x,y) := by simp [keepGate,val,a,u,v]
  have e : stage Q.root = (x ^^^ y) :: stage P.root := by
    change stage ((x,y)::P.root) = _;rw [stage,if_pos k];rfl
  have t : wires Q.root = stage Q.root := by rw [e,←b.core];rfl
  have l : stage P.root ⊆ stage Q.root := by rw [e];exact fun _ h => List.mem_cons_of_mem _ h
  have d : ∀ i, (P.run i).map val ⊆ (Q.run i).map val := fun _ => List.Subset.refl _
  refine ⟨Q,⟨wf_cons.mpr ⟨by rw [b.core];exact ⟨u,v⟩,b.wf⟩,⟨by rwa [b.core],b.fr⟩,t,
    fun _ h => l (b.cover h),fun i s => Bundle.monoRun (b.ready i s) (extSupply l d i)⟩,
    bigger l d,by unfold top;rw [e];exact List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
  have w : Bundle.size Q = Bundle.size P := rfl
  rw [Bundle.totalCost,Bundle.totalCost,w,keptStep _ t.symm,keptStep _ b.core.symm]
  change P.root.length+1+_ ≤ _;omega

end
end MC.Cut.Strip.Harbor
