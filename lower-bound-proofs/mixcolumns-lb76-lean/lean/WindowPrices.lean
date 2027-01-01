import GiftTen
import LocalWindows
namespace MC.Cut.Strip.Fold.Triad.LocalWindows
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {i : Nat} {x : Mask} {g : Gate}

private theorem noExtra (h : runs [] G) : wellFormed G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [runs,List.nil_append] at h
    exact wf_cons.mpr ⟨⟨h.1,h.2.1⟩,ih h.2.2⟩

private theorem withExtra (h : runs [x] G) : GiftTen.WF x G := by
  induction G with
  | nil => trivial
  | cons g G ih =>
    rw [runs] at h
    exact ⟨h.1,h.2.1,ih h.2.2⟩

private theorem cols (b : i ∈ [2,5,6]) :
    primary (col i) = [row i,row (8+i),row (16+i),row (24+i)] := by
  simp at b;rcases b with rfl|rfl|rfl <;> rfl

theorem twelve (p : Valid F) (b : i ∈ [2,5,6]) (h : covers F i []) :
    12 ≤ (F.filter (here i)).length := by
  obtain ⟨a,c⟩ := extract p b h
  rw [List.nil_append,cols b] at c
  exact Nat.le_trans (GiftTen.twelve b (noExtra a) c) (less F F i)

theorem ten (p : Valid F) (b : i ∈ [2,5,6])
    (h : ∃ d : Gate, ∀ g ∈ F, special F i g → g = d) :
    10 ≤ (F.filter (here i)).length := by
  by_cases e : ∃ g ∈ F, special F i g
  · obtain ⟨g,m,v⟩ := e
    obtain ⟨d,k⟩ := h
    have c : covers F i [val d] := by
      intro a l t;rw [k a l t];exact List.mem_cons_self
    obtain ⟨u,z⟩ := extract p b c
    rw [cols b] at z
    have t := GiftTen.nine b (withExtra u) z
    have := cheaper m v
    omega
  have c : covers F i [] := fun g m u => False.elim (e ⟨g,m,u⟩)
  exact Nat.le_trans (by decide) (twelve p b c)
end
end MC.Cut.Strip.Fold.Triad.LocalWindows
