import QuietTranspose
import StripRoute
import Contact
import Innovations
import BeltExact

namespace MC.QuietMap
open MC.QuietTranspose
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- The twelve AES outputs missing stripes 0, 3 and 7. -/
def indices : List Nat := [2,10,18,26,5,13,21,29,6,14,22,30]
def targets : List Mask := indices.map row

/-- All twenty input bits used by these outputs. -/
def columns : List Nat := [1,9,17,25,2,10,18,26,4,12,20,28,5,13,21,29,6,14,22,30]

/-- Reverse the byte cycle on stripes 5 and 6.
    The last eight requested rows are assigned bits 4 through 7 and 0 through 3.
    This makes the low byte of the transposed map precisely the belt problem. -/
def requests : Requests := targets.zip ([8,9,10,11,4,7,6,5,0,3,2,1].map unit)
def transposed : List Mask := columns.map (fun i => QuietTranspose.read i requests)
def low (x : Mask) : Belt.Val := x.truncate 8
def extra (g : Gate) : Bool :=
  decide (low (val g) ∉ Belt.basis ∧ low (val g) ∉ Belt.targets)

private def good :=
  (requests.map Prod.fst == targets) &&
  (requests.map Prod.snd).all inputs.contains &&
  decide columns.Nodup &&
  columns.all (fun i => decide (i < 32)) &&
  columns.all (fun i => QuietTranspose.read i requests != 0) &&
  decide transposed.Nodup &&
  transposed.all (fun x => !inputs.contains x && (Belt.basis.contains (low x) || Belt.targets.contains (low x))) &&
  (inputs.map low).all Belt.basis.contains &&
  Belt.targets.all (transposed.map low).contains

private theorem facts :
    requests.map Prod.fst = targets ∧ requests.map Prod.snd ⊆ inputs ∧
    columns.Nodup ∧ (∀ j ∈ columns, j < 32) ∧
    (∀ j ∈ columns, QuietTranspose.read j requests ≠ 0) ∧ transposed.Nodup ∧
    (∀ x ∈ transposed, x ∉ inputs ∧ (low x ∈ Belt.basis ∨ low x ∈ Belt.targets)) ∧
    (inputs.map low ⊆ Belt.basis) ∧ Belt.targets ⊆ transposed.map low := by
  have a : good := by native_decide
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq,Bool.not_eq_true',
    ←Bool.not_eq_true] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e,u⟩,b⟩,r⟩,n⟩,d⟩,h⟩,s⟩,c⟩ := a
  exact ⟨e,fun _ m => u _ m,b,r,n,d,h,fun _ m => s _ m,fun _ m => c _ m⟩

/-- A transposed circuit needs all twenty non-input targets and at
    least six other gates to generate the projected belt. -/
theorem lower26 {T : List Gate} (wf : wellFormed T) (s : transposed ⊆ wires T) :
    26 ≤ T.length := by
  obtain ⟨_,_,_,_,_,nd,h,init,cover⟩ := facts
  let H := (T.filter extra).map (fun g => low (val g))
  have reach (v) (m : v ∈ Belt.targets) : Belt.Reach H v := by
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp (cover m)
    apply MC.Cut.Strip.ancestors (P := fun x => Belt.Reach H (low x)) wf _ _ (s k)
    · exact fun y i _ => .base (init (List.mem_map.mpr ⟨y,i,rfl⟩))
    intro g mg a b
    by_cases q : low (val g) ∈ Belt.basis
    · exact .base q
    have eq : low (val g) = low g.1 ^^^ low g.2 := by unfold val low;bv_decide
    rw [eq];apply Belt.Reach.step a b
    rw [←eq]
    by_cases u : low (val g) ∈ Belt.targets
    · exact .inl u
    exact .inr (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,decide_eq_true ⟨q,u⟩⟩,rfl⟩)
  have a := Belt.lower H reach
  rw [show H.length = (T.filter extra).length from List.length_map _] at a
  have b : transposed ⊆ (T.filter (fun g => !extra g)).map val := by
    intro x m
    obtain ⟨ni,v⟩ := h _ m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp ((List.mem_append.mp (s m)).resolve_right ni)
    apply List.mem_map.mpr
    refine ⟨g,List.mem_filter.mpr ⟨mg,?_⟩,rfl⟩
    rcases v with v|v <;> simp [extra,v]
  have n := MC.Reverse.subLen nd (ys := (T.filter (fun g => !extra g)).map val) (fun _ m => b m)
  rw [show transposed.length = 20 from rfl,List.length_map] at n
  have p (L : List Gate) : (L.filter extra).length + (L.filter (fun g => !extra g)).length = L.length := by
    induction L with
    | nil => rfl
    | cons g L ih => cases e : extra g <;> simp [e] <;> omega
  have := p T
  omega

/-- No gate restrictions or uniqueness assumptions are needed.
    The computational task here is to produce the twelve quiet rows. -/
theorem lower34 {F : List Gate} (wf : wellFormed F) (rows : targets ⊆ wires F) :
    34 ≤ F.length := by
  obtain ⟨e,m,d,r,n,_⟩ := facts
  obtain ⟨T,w,a,k⟩ := transpose (R := requests) wf (by rwa [e]) m d r n
  have b : transposed ⊆ wires T := by
    intro x h
    obtain ⟨j,l,rfl⟩ := List.mem_map.mp h
    exact a j l
  have := lower26 w b
  rw [show requests.length = 12 from rfl,show columns.length = 20 from rfl] at k
  omega

end MC.QuietMap
