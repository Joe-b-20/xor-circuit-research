import FlowChain

namespace MC.Cut.Strip.Fold.Triad.LocalWindows
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
noncomputable section
variable {F G : List Gate} {i : Nat} {x : Mask} {g : Gate}

def inside (i : Nat) (x : Mask) := seeAt i x = x ∧ x ≠ 0
def here (i : Nat) (g : Gate) := decide (inside i (val g))
def normal (i : Nat) (g : Gate) := inside i g.1 ∧ inside i g.2
def cut (F : List Gate) (i : Nat) (g : Gate) :=
  here i g && usedAt F i (val g) && decide (normal i g)
def special (F : List Gate) (i : Nat) (g : Gate) :=
  here i g ∧ usedAt F i (val g) ∧ ¬normal i g

def runs (P : List Mask) : List Gate → Prop
  | [] => True
  | g::L => g.1 ∈ P ++ wires L ∧ g.2 ∈ P ++ wires L ∧ runs P L

def covers (F : List Gate) (i : Nat) (P : List Mask) :=
  ∀ g ∈ F, special F i g → val g ∈ P

theorem position (b : i ∈ [2,5,6]) : i ∈ positions :=
  (by decide : [2,5,6] ⊆ positions) b

private theorem keep {P : List Mask} (a : covers F i P) (sub : G ⊆ F)
    (m : x ∈ wires G) (w : usedAt F i x) (s : inside i x) :
    x ∈ P ++ wires (G.filter (cut F i)) := by
  rcases List.mem_append.mp m with u|v
  · obtain ⟨g,h,rfl⟩ := List.mem_map.mp u
    have d : here i g := decide_eq_true s
    by_cases n : normal i g
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨h,Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨d,w⟩,decide_eq_true n⟩⟩)))
    exact List.mem_append_left _ (a g (sub h) ⟨d,w,n⟩)
  exact List.mem_append_right _ (List.mem_append_right _ v)

theorem extract {P : List Mask} (p : Valid F) (b : i ∈ [2,5,6]) (a : covers F i P) :
    runs P (F.filter (cut F i)) ∧ primary (col i) ⊆ P ++ wires (F.filter (cut F i)) := by
  constructor
  · suffices ∀ G : List Gate, G ⊆ F → wellFormed G → runs P (G.filter (cut F i)) from
      this F (List.Subset.refl _) p.ok.1
    intro G
    induction G with
    | nil => intro _ _;trivial
    | cons g L ih =>
      intro sub wf
      obtain ⟨m,s⟩ := List.cons_subset.mp sub
      obtain ⟨⟨l,r⟩,u⟩ := wf_cons.mp wf
      rw [List.filter_cons]
      split
      next h =>
        obtain ⟨e,n⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨v,w⟩ := p.closed g m i (position b) (Bool.and_eq_true_iff.mp e).2
        obtain ⟨y,z⟩ := of_decide_eq_true n
        exact ⟨keep a s l v y,keep a s r w z,ih s u⟩
      exact ih s u
  intro x m
  have t : ∀ j ∈ [2,5,6], primary (col j) ⊆ outputs ∧ (0:Mask) ∉ primary (col j) := by decide
  exact keep a (List.Subset.refl _) (p.ok.2 _ ((t i b).1 m)) (Routes.selected m)
    ⟨Lens.dest (position b) m,fun e => (t i b).2 (e ▸ m)⟩

theorem less (F L : List Gate) (i : Nat) :
    (L.filter (cut F i)).length ≤ (L.filter (here i)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h : cut F i a → here i a := fun t =>
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
    simp only [List.filter_cons]
    grind only [List.length_cons]

theorem cheaper (m : g ∈ F) (k : special F i g) :
    (F.filter (cut F i)).length + 1 ≤ (F.filter (here i)).length := by
  have d : cut F i g = false := by simp [cut,k.2.2]
  suffices ∀ L : List Gate, g ∈ L →
      (L.filter (cut F i)).length + 1 ≤ (L.filter (here i)).length from this F m
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    intro u
    have sub := less F L i
    rcases List.mem_cons.mp u with rfl|v
    · simp [d,k.1,sub]
    have := ih v
    have h : cut F i a → here i a := fun t =>
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
    simp only [List.filter_cons]
    grind only [List.length_cons]

private theorem cleanParent (p : Valid F) (b : i ∈ [2,5,6]) (z : i ∉ affected F)
    (w : usedAt F i x) (m : x ∈ wires F) : seeAt i x = x ∨ seeAt i x = 0 := by
  by_cases h : x ∈ stage F
  · by_cases n : seeAt i x = 0
    · exact .inr n
    exact .inl (Lens.intact (position b) ((stageInfo p.fr).2.2.1 _ h) n)
  rcases List.mem_append.mp m with u|u
  · obtain ⟨g,k,rfl⟩ := List.mem_map.mp u
    have t := Lens.charged (g:=g) (position b) w h
    have nd : ¬dropHigh i := by simp at b;rcases b with rfl|rfl|rfl <;> decide
    rw [place,if_neg (by simp [nd])] at t
    have bl : block i = i := by simp at b;rcases b with rfl|rfl|rfl <;> decide
    left
    exact Classical.byContradiction (fun q => z (List.mem_filter.mpr
      ⟨bl ▸ blockMem (position b),decide_eq_true ⟨i,g,k,t,bl,q⟩⟩))
  exact False.elim (h ((stageInfo p.fr).1 u))

theorem cleanCover (p : Valid F) (b : i ∈ [2,5,6]) (z : i ∉ affected F)
    (nz : ∀ g ∈ F, g.1 ≠ 0 ∧ g.2 ≠ 0) : covers F i [] := by
  rintro g m ⟨r,u,n⟩
  obtain ⟨l,t⟩ := p.closed g m i (position b) u
  obtain ⟨q,k⟩ := of_decide_eq_true r
  obtain ⟨v,w⟩ := Flow.parents p m
  have j := cleanParent p b z l v
  have y := cleanParent p b z t w
  obtain ⟨d,e⟩ := nz g m
  apply False.elim
  apply n
  unfold normal inside seeAt val at *
  bv_decide
end
end MC.Cut.Strip.Fold.Triad.LocalWindows
