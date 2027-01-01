import DropMixed
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {s k : Nat} {P : Bundle.Plan} {ρ : Mask → Mask}

/-- Pad the requests with unused nonunits so that, counting the initial
nonunit, a set of six is available to synthesize in dependency order. -/
def synthFive (k : Nat) (a : Nib) (D : BitVec 16) :=
  let rest := keys.filter (fun u => u != a && !atoms4.contains u && !member D u)
  let L := requests D ++ rest.take (5 - (requests D).length)
  assemble k (a::atoms4) L 5

theorem fiveSets : ∀ D : BitVec 16, D &&& 0x117 = 0 → (requests D).length ≤ 5 →
    ∀ a : Nib, a ∉ atoms4 → a ∉ requests D → ∀ k ∈ positions,
      let G := synthFive k a D
      let I := spread k a :: (0:Mask) :: inputs
      G.length ≤ 5 ∧ readyList I G ∧
        ∀ u ∈ requests D, spread k u ∈ G.map val ++ I := by native_decide

theorem buyRequestedFive (ks : k ∈ positions) (b : Build [] P)
    (has : ∃ a : Nib, a ∉ atoms4 ∧ spread k a ∈ top P) (L : Word) (low : L.length ≤ 5) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (∀ x ∈ L, localTo k x → x ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  obtain ⟨a,na,ma⟩ := has
  let U := fun v => v ∈ L.map (nib k) ∧ v ∉ atoms4 ∧ v ≠ a
  let T := requests (setOfNibs U)
  have sub : T ⊆ L.map (nib k) := fun _ h => ((inSet U _).mp h).1
  have nd : T.Nodup := (show keys.Nodup by decide).filter _
  have bound := subLen nd sub
  rw [List.length_map] at bound
  have fresh : a ∉ T := fun m => ((inSet U _).mp m).2.2 rfl
  obtain ⟨num,ready,sup⟩ := fiveSets _ (noAtoms U (fun _ h => h.2.1))
    (Nat.le_trans bound low) a na fresh k ks
  obtain ⟨Q,c,inc,give,v⟩ := runList b (List.cons_subset.mpr ⟨ma,inputTop b⟩) ready
  refine ⟨Q,c,inc,?_,by omega⟩
  intro x m h
  rw [←spreadEq ks h]
  by_cases eq : nib k x = a
  · rw [eq];exact inc ma
  by_cases at0 : nib k x ∈ atoms4
  · exact inputTop c ((show ∀ j ∈ positions, ∀ u ∈ atoms4, spread j u ∈ (0:Mask)::inputs
      by native_decide) _ ks _ at0)
  exact give (sup _ ((inSet U _).mpr ⟨List.mem_map_of_mem m,at0,eq⟩))

theorem buyMixFive (p : Valid F) (l : Lin ρ) (al : Aligned F ρ) (ks : k ∈ positions)
    (b : Build [] P) (has : ∃ a : Nib, a ∉ atoms4 ∧ spread k a ∈ top P)
    (low : (mix F ρ s k).length ≤ 5) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧
      (∀ g ∈ F, val g ∉ stage F → ∀ i ∈ positions, block i = s → usedAt F i (val g) →
        ¬localTo k (seeAt i (ρ (val g))) → ∀ x, (x = g.1 ∨ x = g.2) → x ∉ stage F →
        localTo k (seeAt i (ρ x)) → seeAt i (ρ x) ∈ top Q) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  obtain ⟨Q,c,inc,h,v⟩ := buyRequestedFive ks b has ((mix F ρ s k).map (wanted F ρ s k))
    (by rw [List.length_map];exact low)
  refine ⟨Q,c,inc,?_,v⟩
  intro g m n i u e j t x d nx kx
  by_cases z : seeAt i (ρ x) = 0
  · rw [z];exact List.mem_cons_self
  have y : g ∈ mix F ρ s k := List.mem_filter.mpr ⟨m,decide_eq_true ⟨n,i,u,e,j,t,x,d,nx,kx,z⟩⟩
  have r : request F ρ s k g (seeAt i (ρ x)) := ⟨i,u,e,j,t,x,d,nx,kx,z,rfl⟩
  exact h _ (List.mem_map.mpr ⟨g,y,wantedEq p l al m r⟩) kx

end
end MC.Cut.Strip.Fold.Triad.Drop
