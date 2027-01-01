import ReadExact
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}


private theorem someBitSum (h : x ∈ sums W) (b : x.getLsbD i) :
    ∃ y ∈ W, y.getLsbD i := by
  induction W generalizing x with
  | nil =>
    have : x = 0 := by simpa [sums] using h
    simp [this] at b
  | cons y W ih =>
    by_cases k : y.getLsbD i
    · exact ⟨y,List.mem_cons_self,k⟩
    have kb : y.getLsbD i = false := by simpa using k
    have u : ∃ z ∈ W, z.getLsbD i := by
      rcases List.mem_append.mp h with r|r
      · exact ih r b
      obtain ⟨v,m,rfl⟩ := List.mem_map.mp r
      exact ih m (by simpa [kb] using b)
    obtain ⟨v,m,vb⟩ := u
    exact ⟨v,List.mem_cons_of_mem _ m,vb⟩

private theorem hasCol (mi : i ∈ axes8) :
    ∃ y ∈ primary (col 2), (Exterior.exterior y).getLsbD i := by
  have all : axes8.all (fun j => (primary (col 2)).any fun y =>
      (Exterior.exterior y).getLsbD j) := by native_decide
  exact List.any_eq_true.mp (List.all_eq_true.mp all _ mi)

/-- Even when earlier column-2 rows re-enter the visible circuit, each
coordinate appears on a label after those rows have been removed. -/
theorem forcedLabelBit (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = Exterior.labels F) (i : Nat) (mi : i ∈ axes8) :
    ∃ a ∈ atBit (pureInputs L) i, a.2.getLsbD i := by
  obtain ⟨y,m,b⟩ := hasCol mi
  have sub : primary (col 2) ⊆ outputs := by decide
  have r : Exterior.exterior y ∈ sums ((Exterior.labels F).filter
      (fun x => !(primary (col 2)).contains x)) :=
    Exterior.propagateLabels p out (p.ok.2 _ (sub m)) (.inr m)
  rw [←eq] at r
  obtain ⟨x,mx,bx⟩ := someBitSum r b
  obtain ⟨k,q⟩ := List.mem_filter.mp mx
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp k
  have t : a ∈ atBit L i := List.mem_filter.mpr ⟨h,bx⟩
  rw [←filteredEq _ _ mi] at t
  exact ⟨a,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(List.mem_filter.mp t).1,q⟩,bx⟩,bx⟩

theorem forcedInputBit (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (z : (F.filter aux2).length = 0) (eq : L.map Prod.snd = Exterior.labels F)
    (i : Nat) (mi : i ∈ axes8) :
    MC.unit i ∈ (atBit (pureInputs L) i).map Prod.snd := by
  obtain ⟨a,h,b⟩ := forcedLabelBit p out eq i mi
  have inp := pureIn (zeroAuxLabels p z eq) _ (List.mem_filter.mp h).1
  refine List.mem_map.mpr ⟨a,h,?_⟩
  rcases List.mem_append.mp mi with r|r
  · exact (axisInfo (t:=1) (by decide) r).2.1 _ inp b
  exact (axisInfo (t:=2) (by decide) r).2.1 _ inp b

#print axioms forcedInputBit
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
