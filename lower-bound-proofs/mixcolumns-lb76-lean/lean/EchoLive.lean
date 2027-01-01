import EchoFanout
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def neededSomewhere (F : List Gate) (x : Mask) := ∃ i ∈ positions, path F i x
def keep (F : List Gate) (g : Gate) := decide (neededSomewhere F (val g))

theorem neededOutput (F : List Gate) (m : x ∈ outputs) : neededSomewhere F x := by
  have a : outputs.all (fun y => positions.any (fun i => (primary (col i)).contains y)) := by
    native_decide
  obtain ⟨i,s,u⟩ := List.any_eq_true.mp (List.all_eq_true.mp a x m)
  exact ⟨i,s,x,List.contains_iff_mem.mp u,.here⟩

theorem trimmed (p : Computes F) : Computes (F.filter (keep F)) := by
  have haveIt (G : List Gate) (x : Mask) (m : x ∈ wires G) (v : neededSomewhere F x) :
      x ∈ wires (G.filter (keep F)) := by
    rcases List.mem_append.mp m with m|m
    · obtain ⟨g,l,rfl⟩ := List.mem_map.mp m
      exact tailVal (List.mem_map_of_mem (List.mem_filter.mpr ⟨l,decide_eq_true v⟩))
    exact List.mem_append_right _ m
  refine ⟨?_,fun x m => haveIt F x (p.2 _ m) (neededOutput F m)⟩
  suffices ∀ G : List Gate, G ⊆ F → wellFormed G → wellFormed (G.filter (keep F)) from
    this F (List.Subset.refl F) p.1
  intro G
  induction G with
  | nil => exact fun _ _ => rfl
  | cons g G ih =>
    intro s w
    obtain ⟨m,n⟩ := List.cons_subset.mp s
    obtain ⟨⟨l,r⟩,v⟩ := wf_cons.mp w
    rw [List.filter_cons];split
    next a =>
      obtain ⟨i,t,y⟩ := of_decide_eq_true a
      exact wf_cons.mpr ⟨⟨haveIt _ _ l ⟨i,t,pathParent m (.inl rfl) y⟩,
        haveIt _ _ r ⟨i,t,pathParent m (.inr rfl) y⟩⟩,ih n v⟩
    exact ih n v

theorem neededAll (p : Minimum F) (a : g ∈ F) : neededSomewhere F (val g) := by
  have z := p.2 _ (trimmed p.1)
  have e := (List.filter_sublist (p:=keep F) (l:=F)).eq_of_length
    (Nat.le_antisymm (List.length_filter_le _ _) z)
  exact of_decide_eq_true (List.filter_eq_self.mp e g a)

theorem noBlanks (p : Minimum F) : Routes.absent F = 0 := by
  suffices ∀ G : List Gate, G ⊆ F → (G.map fun g => 1 - weightAt F g).sum = 0 from
    this F (List.Subset.refl _)
  intro G
  induction G with
  | nil => exact fun _ => rfl
  | cons g G ih =>
    intro s
    obtain ⟨m,n⟩ := List.cons_subset.mp s
    rw [List.map_cons,List.sum_cons,ih n,weightAt,retained]
    split
    · omega
    next a =>
      obtain ⟨i,u,z⟩ := neededAll p m
      have := List.length_pos_of_mem (charged (g:=g) u (decide_eq_true (.inl z)) a)
      omega

theorem chooseShortest (h : Computes G) :
    ∃ F, Minimum F ∧ F.length ≤ G.length := by
  suffices ∀ n, ∀ G : List Gate, Computes G → G.length ≤ n →
      ∃ F, Minimum F ∧ F.length ≤ G.length from this _ G h (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun G a e => ⟨G,⟨a,fun H _ => by omega⟩,Nat.le_refl _⟩
  | succ n ih =>
    intro G a l
    by_cases m : ∃ F, Computes F ∧ F.length < G.length
    · obtain ⟨F,b,v⟩ := m
      obtain ⟨K,c,k⟩ := ih F b (by omega)
      exact ⟨K,c,by omega⟩
    exact ⟨G,⟨a,fun H b => Nat.le_of_not_gt (fun t => m ⟨H,b,t⟩)⟩,Nat.le_refl _⟩

end
end MC.Cut.Strip.Echo
