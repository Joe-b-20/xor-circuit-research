import UniqueInputs
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
variable {i : Nat}

/-- The eight distinguished coordinates enter as unique input labels. -/
def direct (F : List Gate) := ∀ i ∈ axes8,
  ∃ g ∈ F.filter incoming, edge g = MC.unit i ∧ (edge g).getLsbD i ∧
    ∀ h ∈ F.filter incoming, (edge h).getLsbD i → h = g

theorem directRead (p : Valid F) (h : direct F) (eq : L.map Prod.snd = labels F)
    (i : Nat) (mi : i ∈ axes8) : TwoHoles.reads (atBit L i) ∈ L.map Prod.fst := by
  obtain ⟨g,m,_,d,u⟩ := h i mi
  let q := fun y : Mask => y.getLsbD i
  let Z := (F.filter incoming).filter (q ∘ edge)
  have nd : Z.Nodup := ((MC.Dual.gatesND p.fr).filter _).filter _
  have le : Z.length ≤ [g].length := subLen nd (by
    intro y j
    obtain ⟨l,b⟩ := List.mem_filter.mp j
    exact List.mem_singleton.mpr (u y l b))
  have gt := List.length_pos_of_mem (show g ∈ Z from List.mem_filter.mpr ⟨m,d⟩)
  have len : (atBit L i).length = Z.length := by
    have z := congrArg (fun l : Word => (l.filter q).length) eq
    simp only [labels,List.filter_map,List.length_map] at z
    exact z
  obtain ⟨a,w⟩ := List.length_eq_one_iff.mp (show (atBit L i).length = 1 by
    rw [List.length_singleton] at le;omega)
  have ml : a ∈ atBit L i := by simp [w]
  rw [w,TwoHoles.reads,TwoHoles.reads,zerosR]
  exact List.mem_map_of_mem (List.mem_filter.mp ml).1
end MC.Cut.Strip.Fold.Triad.Exterior
