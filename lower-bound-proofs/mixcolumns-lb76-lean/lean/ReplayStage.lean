import RippleResult
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

/-- A single-position target needs at most three extra stage gates, with
no hypothesis on the pre-existing helpers on that stripe. -/
def leaf (i : Nat) (u : Nib) (c : Nat) : Mask :=
  if u.getLsbD c then bitAt c i else 0

theorem fourLeaves (h : singleLane x) :
    ∃ a ∈ (0:Mask)::inputs, ∃ b ∈ (0:Mask)::inputs,
    ∃ c ∈ (0:Mask)::inputs, ∃ d ∈ (0:Mask)::inputs,
      singleLane (a ^^^ b) ∧ singleLane (c ^^^ d) ∧
      (a ^^^ b) ^^^ (c ^^^ d) = x := by
  by_cases n : x = 0
  · exact ⟨0,List.mem_cons_self,0,List.mem_cons_self,0,List.mem_cons_self,
      0,List.mem_cons_self,by decide,by decide,by simp [n]⟩
  obtain ⟨i,s,m⟩ := Lens.someLane n
  have e : x &&& stripe i = x := singleOK h i s m
  have table : ∀ j ∈ positions, ∀ u : Nib,
      let a := leaf j u 0
      let b := leaf j u 1
      let c := leaf j u 2
      let d := leaf j u 3
      let v := (a ^^^ b) ^^^ (c ^^^ d)
      a ∈ (0:Mask)::inputs ∧ b ∈ (0:Mask)::inputs ∧ c ∈ (0:Mask)::inputs ∧
      d ∈ (0:Mask)::inputs ∧ singleLane (a ^^^ b) ∧ singleLane (c ^^^ d) ∧
      v &&& stripe j = v ∧ nib j v = u := by native_decide
  obtain ⟨a,b,c,d,u,v,l,k⟩ := table i s (nib i x)
  exact ⟨_,a,_,b,_,c,_,d,u,v,l.symm.trans ((MC.Cut.extract i s _ _ k).trans e)⟩

theorem supplyOne (b : Build F P) (s : singleLane x) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ x ∈ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 3 := by
  obtain ⟨a,ma,c,mc,d,md,e,me,u,v,k⟩ := fourLeaves s
  have l : (0:Mask)::inputs ⊆ top P :=
    fun _ h => List.mem_cons.mpr ((List.mem_cons.mp h).imp_right
      fun m => (stageInfo b.fr).1 m)
  obtain ⟨Q,j,t,r,w⟩ := b.extendBase (l ma) (l mc) u
  obtain ⟨R,i,z,r',w'⟩ := j.extendBase (t.base (l md)) (t.base (l me)) v
  obtain ⟨S,f,y,o,h⟩ := i.extendBase (z.base r) r' (k.symm ▸ s)
  rw [k] at o
  exact ⟨S,f,fun _ m => y.base (z.base (t.base m)),o,by omega⟩

/-- Build the requested values jointly. The cost can be reduced further
by supplying a better implementation of the same set. -/
theorem supplyList (b : Build F P) (v : ∀ x ∈ I, singleLane x) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ I ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 3 * I.length := by
  induction I with
  | nil => exact ⟨P,b,List.Subset.refl _,by simp,by simp⟩
  | cons x I ih =>
    obtain ⟨Q,d,s,l,u⟩ := ih (fun _ m => v _ (List.mem_cons_of_mem _ m))
    obtain ⟨R,e,t,w,n⟩ := supplyOne d (v x List.mem_cons_self)
    exact ⟨R,e,fun _ m => t (s m),List.cons_subset.mpr ⟨w,fun _ m => t (l m)⟩,
      by rw [List.length_cons];omega⟩

theorem makeRoot (p : Valid F) (u : ∀ x ∈ I, singleLane x) :
    ∃ H, wellFormed H ∧ Fresh H ∧ stage F ⊆ stage H ∧ I ⊆ (0:Mask)::stage H ∧
      kept H ≤ kept F + 3 * I.length := by
  obtain ⟨P,b,z⟩ := beginBuild p
  obtain ⟨Q,d,_,m,h⟩ := supplyList b u
  exact ⟨Q.root,d.wf,d.fr,d.cover,m,by unfold Bundle.totalCost at *;omega⟩

end
end MC.Cut.Strip.Replay
