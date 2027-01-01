import EchoWindows
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

theorem coverAll (q : Exact F T r) (z : T.getLsbD t) :
    (Routes.shared F).map val ⊆ (rootsAt r t).flatMap (band F) := by
  intro x m
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,e⟩ := sharedMem.mp h
  obtain ⟨i,j,v⟩ := orient q l e
  obtain ⟨u,b,n⟩ := pickRoot (List.mem_filter.mp v.2.2.2.1).1 (reachable q z v)
  exact List.mem_flatMap.mpr ⟨u,b,member.mpr ⟨g,l,e,⟨j,v.2.2.2.1,n⟩,rfl⟩⟩

theorem repeatBound (q : Exact F T r) (z : T.getLsbD t) : repeats F ≤ capacityAt r t := by
  have n : ((Routes.shared F).map val).Nodup := injMapND ((gatesND q.valid.fr).filter _)
    (fun _ a _ b k => sameGate q.valid.fr (sharedMem.mp b).1 (sharedMem.mp a).1 k)
  have c := subLen n (fun _ m => coverAll q z m)
  rw [List.length_map,q.number,List.length_flatMap] at c
  obtain ⟨H,w⟩ := prepare q.valid T
  apply Nat.le_trans c
  suffices ∀ L : List Nat, L ⊆ rootsAt r t →
      (L.map (fun i => (band F i).length)).sum ≤ (L.map (fun i => (goals i).length)).sum
    from this _ (List.Subset.refl _)
  intro L
  induction L with
  | nil => exact fun _ => Nat.le_refl _
  | cons j L ih =>
    intro u
    obtain ⟨m,o⟩ := List.cons_subset.mp u
    obtain ⟨s,v⟩ := validRoot q z m
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (system q w s v).capacity (ih o)

theorem localFloor (q : Exact F T r) (a : 0 < repeats F) (z : T.getLsbD t) :
    (capacityAt r t = 4 ∧ 86 + Routes.absent F ≤ F.length) ∨
    (capacityAt r t = 8 ∧ 82 + Routes.absent F ≤ F.length) ∨
    (capacityAt r t = 12 ∧ exception r t ∧ 78 + Routes.absent F ≤ F.length) := by
  have u := repeatBound q z
  have m := q.focus
  have k : r ∈ affected F := by rw [m];simp
  have h := geometry (List.mem_filter.mp k).1 (BitVec.lt_of_getLsbD z)
  have := Routes.balance F
  have := Lens.ninety q.valid a
  rcases h with h|h|h|⟨h,l⟩
  · omega
  · exact .inl ⟨h,by omega⟩
  · exact .inr (.inl ⟨h,by omega⟩)
  exact .inr (.inr ⟨h,l,by omega⟩)

/-- Directly in physical gates, with no depth or choice-of-basis assumption.
The routed-cost hypothesis matters. -/
theorem floor78 (p : Valid F) (v : routedCost F ≤ 90) : 78 ≤ F.length := by
  by_cases k : F.length ≤ 87
  · have := Lens.transfer p k
    obtain ⟨T,r,q⟩ := exact90 p v (by omega)
    obtain ⟨t,z⟩ := bitOf q.nz
    rcases localFloor q (by omega) z with a|a|a <;> omega
  omega

theorem smallNeeds91 (p : Valid F) (v : F.length ≤ 77) :
    91 ≤ routedCost F ∧ 14 + Routes.absent F ≤ repeats F := by
  have h : 91 ≤ routedCost F := Nat.le_of_not_gt (fun y => by
    have := floor78 p (by omega);omega)
  have := Routes.balance F;omega

end
end MC.Cut.Strip.Echo
